import TOD4_GRAPH_ACTUAL_SMOOTH_VARIATIONAL_TRUE_STRONG_R3
import Mathlib.Analysis.Calculus.MeanValue

/-! A genuine L² scalar with vanishing local distributional gradient
is the same almost-everywhere constant on a smaller connected chart.
This is the analytic step of the physical Poincaré kernel argument. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_cube_smooth_zero_weak_reads_stationary
    (W : Opens CubePoint) (u q : CubePoint→ℝ)
    (qC : ContDiffOn ℝ ∞ q W) (same : q=ᵐ[cubeLebesgue.restrict W] u)
    (k : Fin 3) (D : TestedWeakDerivative cubeLebesgue W (cubeCoordinate k) u (fun _=>0)) :
    EqOn (chartDirectional (cubeCoordinate k) q) (fun _=>0) W := by
  let a := cubeCoordinate k
  let L := chartDirectional a q
  have c : ContinuousOn L W :=
    ((qC.fderiv_of_isOpen W.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const)
  have I : LocallyIntegrableOn L W cubeLebesgue := c.locallyIntegrableOn W.isOpen.measurableSet
  have test (p : CubePoint→ℝ) (hp : SmoothLocalTest W p) :
      (∫ y,p y*L y ∂cubeLebesgue)=0 := by
    let J := fun y=>p y*q y
    have JC : ContDiff ℝ ∞ J := actual_cube_cutoff_extension_smooth_only_local W p q hp.1 hp.2.2 qC
    have JS : tsupport J⊆tsupport p := tsupport_mul_subset_left
    have JK := hp.2.1.of_isClosed_subset (isClosed_tsupport _) JS
    have formula : chartDirectional a J=
        fun y=>chartDirectional a p y*q y+p y*L y := by
      funext y
      by_cases Y : y∈W
      · have qd := (qC.contDiffAt (W.isOpen.mem_nhds Y)).differentiableAt (by simp)
        have pd := hp.1.differentiable (by simp) y
        change (fderiv ℝ (p*q) y) a=_
        rw [fderiv_mul pd qd]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,chartDirectional,L]
        ring
      · have p0 : p y=0 := image_eq_zero_of_notMem_tsupport (fun h=>Y (hp.2.2 h))
        have P : chartDirectional a p y=0 := image_eq_zero_of_notMem_tsupport
          (fun h=>Y ((hp.directional a).2.2 h))
        have J0 : chartDirectional a J y=0 := image_eq_zero_of_notMem_tsupport
          (fun h=>Y (hp.2.2 (JS (tsupport_fderiv_apply_subset ℝ a h))))
        simp only [p0,P,J0,zero_mul,add_zero]
    have cI := (hp.directional a).integrable_mul (qC.continuousOn.locallyIntegrableOn
      (μ:=cubeLebesgue) W.isOpen.measurableSet)
    have fI := hp.integrable_mul I
    have e : (∫ y,chartDirectional a p y*q y ∂cubeLebesgue)=∫ y,chartDirectional a p y*u y ∂cubeLebesgue := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' W.isOpen.measurableSet).mp same] with y Y
      by_cases hy : y∈W
      · rw [Y hy]
      · rw [show chartDirectional a p y=0 from image_eq_zero_of_notMem_tsupport
          (fun h=>hy ((hp.directional a).2.2 h)),zero_mul,zero_mul]
    have E := D p hp
    change (∫ y,p y*0 ∂cubeLebesgue)= -(∫ y,chartDirectional a p y*u y ∂cubeLebesgue) at E
    simp only [mul_zero,integral_zero,zero_eq_neg] at E
    have F := actual_cube_compact_directional_integral_zero J (JC.of_le (by simp)) JK a
    rw [formula,integral_add cI fI,e,E,zero_add] at F
    exact F
  have Z := W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero I (fun p pC pK pS=>by
    simpa only [smul_eq_mul] using test p ⟨pC,pK,pS⟩)
  have E : L=ᵐ[cubeLebesgue.restrict W] (fun _=>0) :=
    (ae_restrict_iff' W.isOpen.measurableSet).mpr Z
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq E W.isOpen c continuousOn_const

theorem actualFilling_cube_L2_zero_gradient_locally_constant
    (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω) (u : CubePoint→ℝ)
    (U : MemLp u 2 (cubeLebesgue.restrict Ω))
    (u₁ : LocallyIntegrableOn u Ω cubeLebesgue)
    (D : ∀ i,TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate i) u (fun _=>0)) :
    ∃ r>0,ball x r⊆Ω ∧ ∃ c : ℝ,u=ᵐ[cubeLebesgue.restrict (ball x r)] (fun _=>c) := by
  classical
  let A := fun i j : Fin 3=>fun _ : CubePoint=>if i=j then (1:ℝ) else 0
  have aC (i j : Fin 3) : ContDiffOn ℝ ∞ (A i j) Ω := contDiffOn_const
  have sym (y : CubePoint) (_ : y∈Ω) (i j : Fin 3) : A i j y=A j i y := by
    simp only [A,eq_comm]
  have ell (y : CubePoint) (_ : y∈Ω) (v : Fin 3→ℝ) :
      (1:ℝ)*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v := by
    rw [one_mul]
    unfold writtenEllipticNorm writtenEllipticEnergy
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [A,ite_true,one_mul]
      ring
    · intro j _ h
      have h' : i≠j := Ne.symm h
      simp [A,h']
    · simp
  obtain ⟨W,hW,WΩ,q,qC,same⟩ :=
    actual_smooth_forced_scalar_on_chart_same_variational_solution Ω x hx A aC sym 1 zero_lt_one ell
      u (fun _=>0) (fun _ _=>0) U contDiffOn_const u₁ (fun _=>locallyIntegrableOn_zero) D
      (fun p hp=>by simp [actualCubeDivergenceVariationalDensity])
  have d (i : Fin 3) : TestedWeakDerivative cubeLebesgue W (cubeCoordinate i) u (fun _=>0) :=
    fun p hp=>D i p ⟨hp.1,hp.2.1,hp.2.2.trans WΩ⟩
  have z (i : Fin 3) := actualFilling_cube_smooth_zero_weak_reads_stationary W u q qC same i (d i)
  obtain ⟨r,hr,rW⟩ := Metric.isOpen_iff.mp W.isOpen x hW
  have grad (y : CubePoint) (hy : y∈ball x r) : fderiv ℝ q y=0 := by
    apply ContinuousLinearMap.ext
    intro a
    have e : a=a.1.1 • cubeCoordinate 0+a.1.2 • cubeCoordinate 1+a.2 • cubeCoordinate 2 := by
      rcases a with ⟨⟨a,b⟩,c⟩
      simp [cubeCoordinate_zero,cubeCoordinate_one,cubeCoordinate_two,
        cubeDirectionX,cubeDirectionY,cubeDirectionZ]
    conv_lhs => rw [e]
    simp only [map_add,map_smul,smul_eq_mul,_root_.zero_apply]
    have R₀ := z 0 (rW hy)
    have R₁ := z 1 (rW hy)
    have R₂ := z 2 (rW hy)
    change (fderiv ℝ q y) (cubeCoordinate 0)=0 at R₀
    change (fderiv ℝ q y) (cubeCoordinate 1)=0 at R₁
    change (fderiv ℝ q y) (cubeCoordinate 2)=0 at R₂
    simp [R₀,R₁,R₂]
  have sameQ (y : CubePoint) (hy : y∈ball x r) : q y=q x := by
    have fbound (w : CubePoint) (hw : w∈ball x r) :
        ‖fderiv ℝ q w-(0 : CubePoint→L[ℝ]ℝ)‖≤0 := by rw [grad w hw,sub_zero,norm_zero]
    have p := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy=>(qC.contDiffAt (W.isOpen.mem_nhds (rW hy))).differentiableAt (by simp))
      fbound
      (mem_ball_self hr) hy
    have B : ‖q y-q x‖≤0 := by simpa using p
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm B (norm_nonneg _)))
  refine ⟨r,hr,rW.trans WΩ,q x,?_⟩
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [(ae_restrict_iff' W.isOpen.measurableSet).mp same] with y Y hy
  exact (Y (rW hy)).symm.trans (sameQ y hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_cube_smooth_zero_weak_reads_stationary
#print axioms EMClassification.Tod4.actualFilling_cube_L2_zero_gradient_locally_constant
