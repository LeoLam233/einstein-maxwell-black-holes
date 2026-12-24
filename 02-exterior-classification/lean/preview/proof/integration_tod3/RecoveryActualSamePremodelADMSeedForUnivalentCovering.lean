import integration_tod3.RecoveryActualBeforeAnyModelStaticInverseDeterminesADMDevelopingGram

/-! The physical optical inverse gives a sheet-counting seed for
the *original* unmarked developing map. No identified MP centers,
already-matched four-chart, choice of handedness, or Cauchy boundary
count is used. The same orthogonal rotation restores the physical
coordinate base on every sufficiently distant ray. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter SpinClifford Tod4 RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_same_static_premodel_supplies_the_finite_fiber_seed
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {B:Type*} (Y:B→SpaceModel) (outer:SpaceModel→B) (R:ℝ)
    (ys:ContDiffOn ℝ 2 (Y ∘ outer) {x|R<‖x‖})
    (static:∀x,R<‖x‖→actualRecoveryPremodelStaticInverseAt D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) (Y ∘ outer) x) :
    ∃ (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (S K:ℝ),R≤S ∧ 0≤K ∧ ∀x,S<‖x‖→
      DifferentiableAt ℝ (Y ∘ outer) x ∧
      ‖Y (outer x)-A x‖≤K ∧ ‖fderiv ℝ (Y ∘ outer) x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ) ∧
      0<(actualNativeSpatialJacobian (fun y=>A.symm (Y (outer y))) x).det := by
  let F := Y ∘ outer
  obtain ⟨A,U,B₀,K,_,K0,normal⟩:=actual_recovery_selected_ADM_normalizes_development_before_any_model_or_poles H τ D F R ys static
  have lim : Tendsto (fun r:ℝ=>B₀*r^(-(3/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul B₀
  obtain ⟨U',small⟩ := eventually_atTop.mp (lim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let S := max R (max U U')
  refine ⟨A,S,K,le_max_left ..,K0,?_⟩
  intro x hx
  have r₀ : R<‖x‖ := (le_max_left ..).trans_lt hx
  have r₁ : U≤‖x‖ := (le_max_left U U').trans ((le_max_right R _).trans hx.le)
  have r₂ : U'≤‖x‖ := (le_max_right U U').trans ((le_max_right R _).trans hx.le)
  have fs : DifferentiableAt ℝ F x := (ys.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds r₀)).differentiableAt (by norm_num)
  obtain ⟨pos,near,bound⟩ := normal x r₁
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  let J := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Id := ContinuousLinearMap.id ℝ SpaceModel
  have chain : fderiv ℝ (fun y=>A.symm (F y)) x=J.comp (fderiv ℝ F x) :=
    (J.hasFDerivAt.comp x fs.hasFDerivAt).fderiv
  have spatial : ‖F x-A x‖≤K := by
    calc
      _=‖A.symm (F x-A x)‖ := (A.symm.norm_map _).symm
      _=‖A.symm (F x)-x‖ := by rw [map_sub,A.symm_apply_apply]
      _≤K := bound
  have nb : ‖fderiv ℝ F x-L‖≤(1/2:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have eq : A.symm ((fderiv ℝ F x-L) v)=(J.comp (fderiv ℝ F x)-Id) v := by
      change A.symm (fderiv ℝ F x v-A v)=A.symm (fderiv ℝ F x v)-v
      rw [map_sub,A.symm_apply_apply]
    rw [←A.symm.norm_map ((fderiv ℝ F x-L) v),eq]
    have n : ‖J.comp (fderiv ℝ F x)-Id‖≤(1/2:ℝ) := by
      rw [←chain]
      exact near.trans (small _ r₂).le
    exact ((J.comp (fderiv ℝ F x)-Id).le_opNorm v).trans (mul_le_mul_of_nonneg_right n (norm_nonneg _))
  exact ⟨fs,spatial,nb,pos⟩

#print axioms actual_recovery_same_static_premodel_supplies_the_finite_fiber_seed
end
end EMClassification.Tod3.Recovery