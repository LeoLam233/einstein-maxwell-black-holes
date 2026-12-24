import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_DEVELOPING_FULL_RANK_JETS_SUPPLY_LOCAL_INVERTIBILITY_AND_SURVIVE_THE_PHYSICAL_MASS_DILATION_AND_RECENTERING_M73
import TOD2_FORWARD_KN_ACTUAL_THE_ROUND_CYLINDER_ORBIT_AND_ORIGINAL_MASS_SELECT_THE_FULL_CARTESIAN_KN_TARGET_AND_ITS_REAL_CLOCK_M27
namespace EMClassification.Tod3.Recovery
open Set Metric Filter Function Tod4 PairedGeometry SpinClifford RestHarmonic KNConverse ConverseGlue
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel

theorem kn_actual_positive_spatial_gram_in_the_true_orbit_atlas_automatically_supplies_all_native_full_rank_developing_jets_without_an_inverse_coframe_or_orientation_choice
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    (A:ActualSpatialMetricAtlas B) (Y:B→SpaceModel) (l:B→ℝ) (lp:∀x,0<l x)
    (charts:∀x:B,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart x) x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart x).symm (A.chart x x))
    (dev:∀q z,z∈(A.chart q).target→ContDiffAt ℝ ∞ (Y∘(A.chart q).symm) z ∧
      (actualNativeSpatialJacobian (Y∘(A.chart q).symm) z).transpose*actualNativeSpatialJacobian (Y∘(A.chart q).symm) z=(l ((A.chart q).symm z))^2 • A.metric q z):
    ∀x:B,∃w:OpenPartialHomeomorph B SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y∘w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y∘w.symm) (w x)).det:=by
  intro x
  let w:=A.chart x
  let z:=w x
  have hx:x∈w.source:=A.memSource x
  have hz:z∈w.target:=w.map_source hx
  obtain ⟨smooth,g⟩:=dev x z hz
  refine ⟨w,hx,(charts x).1,(charts x).2,smooth,isUnit_iff_ne_zero.mpr ?_⟩
  intro zero
  have d:=congrArg Matrix.det g
  change (actualNativeSpatialJacobian (Y∘w.symm) z).det=0 at zero
  change ((actualNativeSpatialJacobian (Y∘w.symm) z).transpose * actualNativeSpatialJacobian (Y∘w.symm) z).det=(_ • A.metric x z).det at d
  rw [Matrix.det_mul,Matrix.det_transpose,zero,zero_mul,Matrix.det_smul] at d
  exact (mul_pos (pow_pos (sq_pos_of_pos (lp _)) _) (A.metricPositive x z hz)).ne' d.symm

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_raw_mass_shell_product_and_its_own_physical_gram_construct_the_true_Kerr_Newman_exterior_clock_and_cartesian_chart_without_any_additional_normalized_jacobian_or_far_marking
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p₀:NNReal) (p1:p₀<1) (lip:LipschitzWith p₀ (normOriginalRestHarmonicSpatialDisplacement D.u))
    (mp:0<D.sameADMMass) (a β d:ℝ) (a0:0≤a) (dn:0≤d) (unit:d^2+a^2+β^2=1)
    (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel)
    (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (l:OrbitSpace H.flow H.outside→ℝ) (lp:∀x,0<l x)
    (P:OrbitSpace H.flow H.outside≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=actualRoundLapseScale d
    let Z:=fun x=>(D.sameADMMass*κ)⁻¹ • (Y x-c)
    (∀q,(P q).2.val=Real.exp (-(P q).1.val) • Z q) →
    (∀x,ContMDiffAt CutModel NativeSpaceModel ∞ (A.chart x) x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (A.chart x).symm (A.chart x x)) →
    (∀q z,z∈(A.chart q).target→ContDiffAt ℝ ∞ (Y∘(A.chart q).symm) z ∧
      (actualNativeSpatialJacobian (Y∘(A.chart q).symm) z).transpose*actualNativeSpatialJacobian (Y∘(A.chart q).symm) z=(l ((A.chart q).symm z))^2 • A.metric q z) →
    ContMDiff CutModel STModel ∞ σ →
    let p:=knActualRoundParameters D.sameADMMass a β d mp a0 unit
    let f:=knActualDevelopedLabelsToPhysicalCartesian D.sameADMMass κ d 0 R
    NormalizesAtEnd H D.a⁻¹ ∧ ∃C:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen p.toPhysicalConverse:Set E),
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (f (Z q))) ∧
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (D.a⁻¹ • H.T x)=eAxis 0) ∧
      ∀x∈H.outside,∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ Z read charts dev sσ
  have rank:=kn_actual_positive_spatial_gram_in_the_true_orbit_atlas_automatically_supplies_all_native_full_rank_developing_jets_without_an_inverse_coframe_or_orientation_choice A Y l lp charts dev
  have good:0<D.sameADMMass*κ:=mul_pos mp (actual_round_lapse_scale_positive d)
  have normed:=(kn_actual_the_true_native_developing_full_rank_jets_give_the_required_local_homeomorphism_and_the_same_regular_normalized_jets_after_one_raw_mass_dilation Y c (D.sameADMMass*κ)⁻¹ (inv_ne_zero good.ne') rank).2
  exact kn_actual_original_round_development_and_ADM_units_supply_the_entire_true_cartesian_chart_clock_and_Killing_generator H τ D p₀ p1 lip mp a β d a0 dn unit Z 0 R P (fun q=>by simpa only [sub_zero] using read q) σ sect normed sσ

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_positive_spatial_gram_in_the_true_orbit_atlas_automatically_supplies_all_native_full_rank_developing_jets_without_an_inverse_coframe_or_orientation_choice
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_raw_mass_shell_product_and_its_own_physical_gram_construct_the_true_Kerr_Newman_exterior_clock_and_cartesian_chart_without_any_additional_normalized_jacobian_or_far_marking
