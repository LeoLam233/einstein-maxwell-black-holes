import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_OVERLAP_CARTESIAN_DIFFERENTIAL_R4
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_WHOLE_FARADAY_PULL_R5
import TOD2_REALIZATION_MP_ACTUAL_BUNDLED_SIGNED_FIELDS_ON_TRUE_PRODUCT_R4
import TOD2_REALIZATION_MP_ACTUAL_CARTESIAN_EXTERIOR_PHYSICAL_FARADAY_BILINEAR_R5
import TOD2_REALIZATION_KN_ACTUAL_OPEN_NATIVE_SPHERE_TRUE_TANGENT_R2

/-! The original physical two-fields on the same whole Cartesian and
signed native carriers agree after the exact genuine overlap differential.
The old proof on nonpolar q parameters is not used as a new overlap. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_both_original_native_fields_agree_on_same_physical_overlap
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (eps:ε^2=1) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j)
    (D:∀(r:ℝ) (n:KNUnitDirection),|r|<δ→0<P.mpSignedCollarDenominator i (r,n.val)) :
    let U:=knSignedOpenRadial (-δ) δ
    let X:=MPActualSignedCollar δ
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ∀x∈e.source,∀u v:TVec x,
      let L:=mfderiv STModel STModel e x
      P.actualMPManifoldExteriorMetric (e x) (L u) (L v)=mpActualSignedProductMetric U P i ε x u v∧
      P.actualMPManifoldExteriorFaraday (e x) (L u) (L v)=mpActualSignedProductFaraday U P i ε x u v := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
  change ∀x∈e.source,∀u v:TVec x,_
  intro x hx u v L
  let r:=x.2.1.val
  let m:=x.2.2.val
  let J:=knActualNativeOpenVelocity U x
  let S:=P.mpActualPhysicalSingularClockShiftVelocity i ε r m
  let z:=e x
  let ρ:P.Exterior:=⟨normMPNativeSpatialProjection z.val,P.actual_mp_exterior_in_original_spatial_model z⟩
  have rp : 0<r:=hx
  have md : spatialDot m m=1:=x.2.2.property
  have se : |r|<δ := abs_lt.mpr x.2.1.property
  have den := (D r x.2.2 (show |r|<δ from se)).ne'
  have Z : ρ.val=P.actualMPBlowupPosition i r m := by
    have H:=P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i ε δ d n sep x hx
    change normMPNativeSpatialProjection (e x).val=_
    rw [H,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).2]
  have A : ∀j,P.actualMPBlowupPosition i r m≠P.center j := by
    rw [←Z]
    exact ρ.property
  have rho : ρ=(⟨P.actualMPBlowupPosition i r m,A⟩:P.Exterior) := Subtype.ext Z
  have tang (w:TVec x) : spatialDot m (J w).2=0 :=
    kn_actual_five_open_velocity_rows_hit_same_sphere_tangent U x w
  have dL (w:TVec x) : (axisRead 0 (L w),normMPNativeSpatialProjection (L w))=S (J w) :=
    P.mp_actual_original_collar_overlap_has_same_true_Cartesian_tangent i ε δ d n sep x hx w
  obtain ⟨G,F⟩:=mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε x u v
  constructor
  · rw [P.actual_mp_manifold_ext_metric_bilinear,dL u,dL v,G]
    change P.metric (axisRead 0 z.val,ρ) (S (J u)) (S (J v))=_
    rw [rho]
    exact P.mp_actual_signed_whole_metric_exactly_is_original_positive_collar_pull i ε
      (axisRead 0 z.val) r m (J u) (J v) eps rp md (tang u) (tang v) A den
  · have A₀ := P.actual_mp_cartesian_original_Faraday_bilinear z (show E from L u) (show E from L v)
    change chartB P.actualMPFullNativeFaraday z.val (show E from L u) (show E from L v)=_
    refine A₀.trans ?_
    rw [dL u,dL v,F]
    change P.maxwell ρ (S (J u)) (S (J v))=_
    rw [rho]
    exact P.mp_actual_signed_Faraday_is_exact_same_original_exterior_pull i ε r m (J u) (J v)
      rp md (tang u) (tang v) A den

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_both_original_native_fields_agree_on_same_physical_overlap
