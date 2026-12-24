import integration_tod3.SpinActualSmoothForcedScalar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The same smooth scalar theorem with only local smoothness of
its physical coefficient and source. A single actual inner bump
makes the charts global for the auxiliary argument; all second
tests on the smaller chart are identical, even at its boundary. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace Metric SpinCompactness
open scoped Topology ContDiff ENNReal BigOperators
noncomputable section

theorem actual_cube_cutoff_extension_smooth_only_local
    (O : Opens CubePoint) (χ p : CubePoint→ℝ) (cχ : ContDiff ℝ ∞ χ)
    (supp : tsupport χ⊆O) (pC : ContDiffOn ℝ ∞ p O) :
    ContDiff ℝ ∞ (fun y=>χ y*p y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y∈O
  · exact cχ.contDiffAt.mul ((pC y h).contDiffAt (O.isOpen.mem_nhds h))
  · have H : y∈(tsupport χ)ᶜ := fun hy=>h (supp hy)
    have E : (fun w=>χ w*p w)=ᶠ[𝓝 y](fun _=>(0:ℝ)) :=
      (isClosed_tsupport χ).isOpen_compl.eventually_mem H |>.mono (fun z hz=>by
        change χ z*p z=0
        rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq E

theorem actual_cube_divergence_same_on_smaller_true_test
    (U : Opens CubePoint) (A A' : Fin 3→Fin 3→CubePoint→ℝ)
    (same : ∀ y∈U,∀ i j,A' i j y=A i j y)
    (p : CubePoint→ℝ) (hp : SmoothLocalTest U p) :
    chartDivergenceScalar A' p=chartDivergenceScalar A p := by
  funext x
  unfold chartDivergenceScalar
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : x∈U
  · have E : (fun y=>A' i j y*chartDirectional (cubeCoordinate j) p y)=ᶠ[𝓝 x]
        (fun y=>A i j y*chartDirectional (cubeCoordinate j) p y) :=
      (U.isOpen.eventually_mem h).mono (fun y hy=>by simp only [same y hy i j])
    unfold chartDirectional
    have F : fderiv ℝ (fun y=>A' i j y*fderiv ℝ p y (cubeCoordinate j)) x=
        fderiv ℝ (fun y=>A i j y*fderiv ℝ p y (cubeCoordinate j)) x := E.fderiv_eq
    rw [F]
  · have z (B : CubePoint→ℝ) :
        chartDirectional (cubeCoordinate i) (fun y=>B y*chartDirectional (cubeCoordinate j) p y) x=0 := by
      have T : tsupport (fun y=>B y*chartDirectional (cubeCoordinate j) p y)⊆U :=
        tsupport_mul_subset_right.trans (hp.directional (cubeCoordinate j)).2.2
      change (fderiv ℝ (fun y=>B y*chartDirectional (cubeCoordinate j) p y) x) (cubeCoordinate i)=0
      rw [fderiv_of_notMem_tsupport ℝ (fun H=>h (T H)),zero_apply]
    rw [z,z]

set_option maxHeartbeats 650000 in
theorem actual_smooth_forced_scalar_on_chart_same_L2
    (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiffOn ℝ ∞ (A i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ0 : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (u f : CubePoint→ℝ) (u2 : MemLp u 2 (cubeLebesgue.restrict Ω))
    (fS : ContDiffOn ℝ ∞ f Ω)
    (eq : weakChartDivergenceEquation cubeLebesgue Ω A u f (fun _ _=>0)) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiffOn ℝ ∞ q W ∧ q=ᵐ[cubeLebesgue.restrict W] u := by
  obtain ⟨d,d0,ball⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  let χ : ContDiffBump x := ⟨d/4,d/2,by positivity,by linarith⟩
  let U : Opens CubePoint := ⟨Metric.ball x (d/4),Metric.isOpen_ball⟩
  have xU : x∈U := Metric.mem_ball_self (by positivity)
  have UΩ : (U : Set CubePoint)⊆Ω := by
    intro y hy
    apply ball
    change dist y x < d/4 at hy
    change dist y x < d
    linarith only [hy,d0]
  have S : tsupport (χ : CubePoint→ℝ)⊆Ω := by
    rw [χ.tsupport_eq]
    intro y hy
    apply ball
    change dist y x≤d/2 at hy
    change dist y x < d
    linarith only [hy,d0]
  have P (y : CubePoint) (hy : y∈U) : χ y=1 :=
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  let A' : Fin 3→Fin 3→CubePoint→ℝ := fun i j y=>χ y*A i j y
  let f' : CubePoint→ℝ := fun y=>χ y*f y
  have cA' (i j : Fin 3) : ContDiff ℝ ∞ (A' i j) :=
    actual_cube_cutoff_extension_smooth_only_local Ω χ (A i j) χ.contDiff S (hA i j)
  have fC' : ContDiff ℝ ∞ f' := actual_cube_cutoff_extension_smooth_only_local Ω χ f χ.contDiff S fS
  have same (y : CubePoint) (hy : y∈U) (i j : Fin 3) : A' i j y=A i j y := by
    unfold A'
    rw [P y hy,one_mul]
  have cS (y : CubePoint) (hy : y∈U) (i j : Fin 3) : A' i j y=A' j i y :=
    (same y hy i j).trans ((sym y (UΩ hy) i j).trans (same y hy j i).symm)
  have cE (y : CubePoint) (hy : y∈U) (v : Fin 3→ℝ) :
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A' i j y) v := by
    convert ell y (UΩ hy) v using 1
    exact congrArg (fun B=>writtenEllipticEnergy B v) (funext fun i=>funext (same y hy i))
  have E : weakChartDivergenceEquation cubeLebesgue U A' u f' (fun _ _=>0) := by
    intro p hp
    rw [actual_cube_divergence_same_on_smaller_true_test U A A' same p hp]
    rw [eq p ⟨hp.1,hp.2.1,hp.2.2.trans UΩ⟩]
    apply integral_congr_ae
    refine Eventually.of_forall (fun y=>?_ )
    by_cases h : y∈U
    · simp only [firstOrderTestLoad,f',P y h,one_mul]
    · have z : p y=0 := image_eq_zero_of_notMem_tsupport (fun H=>h (hp.2.2 H))
      simp only [firstOrderTestLoad,z,zero_mul]
  obtain ⟨W,xW,WU,q,qC,Q⟩ := actual_smooth_forced_scalar_same_L2_local U x xU A' cA' cS κ κ0 cE
    u f' (u2.mono_measure (Measure.restrict_mono UΩ le_rfl)) fC' E
  exact ⟨W,xW,WU.trans UΩ,q,qC,Q⟩

#print axioms actual_cube_cutoff_extension_smooth_only_local
#print axioms actual_cube_divergence_same_on_smaller_true_test
#print axioms actual_smooth_forced_scalar_on_chart_same_L2
end
end EMClassification.Tod3.SpinWeak
