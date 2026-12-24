import integration_tod3.SpinActualScalarSystemTranslatedSmooth
import integration_tod3.SpinActualNativeGreenIntegral
import integration_tod3.SpinActualSpaceCubeVolume

/-! Smooth scalar forcing in the true cube chart. Add exactly
one constant species, not a fictitious weak derivative; its
source-free row is ordinary compactly supported integration by
parts in the same physical measure. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff ENNReal BigOperators
noncomputable section

theorem actual_cube_compact_directional_integral_zero
    (p : CubePoint→ℝ) (s : ContDiff ℝ 1 p) (k : HasCompactSupport p) (v : CubePoint) :
    (∫ x,chartDirectional v p x ∂cubeLebesgue)=0 := by
  let T := actualSpaceCubeCL
  let P : SpaceModel→ℝ := p ∘ T
  let w := T.symm v
  have hP : ContDiff ℝ 1 P := s.comp T.contDiff
  let K := T.symm '' tsupport p
  have Kc : IsCompact K := (show IsCompact (tsupport p) from k).image T.symm.continuous
  have KP : HasCompactSupport P := by
    apply Kc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Kc.isClosed
    intro x hx
    exact ⟨T x,subset_closure (show p (T x)≠0 from hx),T.symm_apply_apply x⟩
  have E (x : SpaceModel) : chartDirectional v p (T x)=fderiv ℝ P x w := by
    have D := (((s.differentiable (by simp) (T x)).hasFDerivAt).comp x T.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ P x=(fderiv ℝ p (T x)).comp T.toContinuousLinearMap at D
    rw [D]
    change fderiv ℝ p (T x) v=fderiv ℝ p (T x) (T w)
    rw [show T w=v from T.apply_symm_apply v]
  have MP : MeasurePreserving T (volume : Measure SpaceModel) cubeLebesgue :=
    actual_spaceCubeCL_preserves_volume
  have Q := MP.integral_comp T.toHomeomorph.isClosedEmbedding.measurableEmbedding (chartDirectional v p)
  rw [←Q]
  have R : (fun x=>chartDirectional v p (T x))=fun x=>fderiv ℝ P x w := funext E
  rw [R]
  exact SpinClifford.actual_native_compact_directional_integral_zero P hP KP w
theorem actual_cube_constant_weak_divergence_homogeneous
    (Ω : Opens CubePoint) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) :
    weakChartDivergenceEquation cubeLebesgue Ω A (fun _=>1) (fun _=>0) (fun _ _=>0) := by
  intro p hp
  simp only [firstOrderTestLoad,mul_zero,Finset.sum_const_zero,add_zero,integral_zero,mul_one]
  let B := fun i j y=>A i j y*chartDirectional (cubeCoordinate j) p y
  have C (i j : Fin 3) : ContDiff ℝ 1 (B i j) :=
    ((hA i j).of_le (by simp)).mul
      (((hp.1.fderiv_right (m:=1) (by simp)).clm_apply contDiff_const) :
        ContDiff ℝ 1 (fun y=>chartDirectional (cubeCoordinate j) p y))
  have K (i j : Fin 3) : HasCompactSupport (B i j) := by
    have k : HasCompactSupport (fun y=>chartDirectional (cubeCoordinate j) p y) :=
      hp.2.1.fderiv_apply ℝ _
    apply k.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra h
    have e := image_eq_zero_of_notMem_tsupport (f:=fun z=>chartDirectional (cubeCoordinate j) p z) (x:=y) h
    apply hy
    change A i j y*chartDirectional (cubeCoordinate j) p y=0
    rw [e,mul_zero]
  have I (i j : Fin 3) :
      Integrable (fun y=>chartDirectional (cubeCoordinate i) (B i j) y) cubeLebesgue :=
    (((C i j).fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      ((K i j).fderiv_apply ℝ _)
  change (∫ y,∑ i : Fin 3,∑ j : Fin 3,chartDirectional (cubeCoordinate i) (B i j) y ∂cubeLebesgue)=0
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _=>I i j)]
  exact Finset.sum_eq_zero (fun j _=>actual_cube_compact_directional_integral_zero (B i j) (C i j) (K i j) _)

def actualAffineForcedScalarSpecies (u : CubePoint→ℝ) : Bool→CubePoint→ℝ
  | false => u
  | true => fun _=>1

def actualAffineForcedScalarSource (f : CubePoint→ℝ) : Bool→Bool→CubePoint→ℝ
  | false,true => f
  | _,_ => fun _=>0

theorem actual_smooth_forced_scalar_same_L2_local
    (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (sym : ∀ y∈Ω,∀ i j,A i j y=A j i y)
    (κ : ℝ) (κ0 : 0<κ)
    (ell : ∀ y∈Ω,∀ v,κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j y) v)
    (u f : CubePoint→ℝ) (u2 : MemLp u 2 (cubeLebesgue.restrict Ω)) (fS : ContDiff ℝ ∞ f)
    (eq : weakChartDivergenceEquation cubeLebesgue Ω A u f (fun _ _=>0)) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : CubePoint→ℝ,ContDiffOn ℝ ∞ q W ∧ q=ᵐ[cubeLebesgue.restrict W] u := by
  let U : Opens CubePoint := ⟨(Ω : Set CubePoint)∩Metric.ball x 1,Ω.isOpen.inter Metric.isOpen_ball⟩
  have xu : x∈U := ⟨hx,Metric.mem_ball_self one_pos⟩
  have UΩ : (U : Set CubePoint)⊆Ω := inter_subset_left
  let _ : IsFiniteMeasure (cubeLebesgue.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    have b : (U : Set CubePoint)⊆Metric.closedBall x 1 :=
      inter_subset_right.trans Metric.ball_subset_closedBall
    exact (measure_mono b).trans_lt (isCompact_closedBall x 1).measure_lt_top⟩
  let uP := actualAffineForcedScalarSpecies u
  let zP := actualAffineForcedScalarSource f
  let fP : Fin 3→Bool→Bool→CubePoint→ℝ := fun _ _ _ _=>0
  have z0 : actualScalarRow (zP false) uP=f := by
    funext y
    simp [actualScalarRow,zP,uP,actualAffineForcedScalarSource,actualAffineForcedScalarSpecies]
  have z1 : actualScalarRow (zP true) uP=0 := by
    funext y
    simp [actualScalarRow,zP,uP,actualAffineForcedScalarSource,actualAffineForcedScalarSpecies]
  have f0 (i : Bool) : (fun k=>actualScalarRow (fP k i) uP)=(fun _ _=>0) := by
    funext k y
    simp [actualScalarRow,fP]
  let S : ActualScalarDivergenceSystem Bool U A := {
    u := uP
    Z := zP
    F := fP
    mu := fun i=>by
      cases i
      · exact u2.mono_measure (Measure.restrict_mono UΩ le_rfl)
      · exact memLp_const 1
    zSmooth := fun i j=>by cases i <;> cases j <;> first | exact fS | exact contDiff_const
    fSmooth := fun _ _ _=>contDiff_const
    equation := fun i=>by
      rw [f0 i]
      cases i
      · rw [z0]
        intro p hp
        exact eq p ⟨hp.1,hp.2.1,hp.2.2.trans UΩ⟩
      · rw [z1]
        exact actual_cube_constant_weak_divergence_homogeneous U A hA
  }
  obtain ⟨W,xW,WU,q,qC,Q⟩ := actual_scalar_system_smooth_any_chart_point U x xu A hA
    (fun y hy=>sym y (UΩ hy)) κ κ0 (fun y hy=>ell y (UΩ hy)) S false
  exact ⟨W,xW,WU.trans UΩ,q,qC,Q⟩

#print axioms actual_cube_compact_directional_integral_zero
#print axioms actual_cube_constant_weak_divergence_homogeneous
#print axioms actual_smooth_forced_scalar_same_L2_local
end
end EMClassification.Tod3.SpinWeak
