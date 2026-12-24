import TOD2_REALIZATION_ACTUAL_LINEAR_RECEIVING_SMOOTH_IDENTITY

/-! The original signed time/radius/sphere overlap is genuinely
smooth also after installing the published four-axis atlas. The
point map is unchanged on both sides. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_original_overlap_smooth_in_the_same_published_tangent_atlas
    (P:Parameters) (ε lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace SpaceTimeModel (KNSignedCollarCarrier lo hi):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiffOn STModel STModel ∞ e e.source∧ContMDiffOn STModel STModel ∞ e.symm e.target := by
  let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P):=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace SpaceTimeModel (KNSignedCollarCarrier lo hi):=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold I ∞ (KNExteriorCarrier P):=kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ (KNSignedCollarCarrier lo hi):=kn_actual_signed_carrier_manifold lo hi
  change ContMDiffOn STModel STModel ∞ e e.source∧ContMDiffOn STModel STModel ∞ e.symm e.target
  have ⟨EF,EB⟩ : ContMDiff I STModel ∞ (id:KNExteriorCarrier P→KNExteriorCarrier P)∧
      ContMDiff STModel I ∞ (id:KNExteriorCarrier P→KNExteriorCarrier P) :=
    actualLinearReceiving_same_point_smooth_both_ways knProductToPublishedModel
  have ⟨CF,CB⟩ : ContMDiff I STModel ∞ (id:KNSignedCollarCarrier lo hi→KNSignedCollarCarrier lo hi)∧
      ContMDiff STModel I ∞ (id:KNSignedCollarCarrier lo hi→KNSignedCollarCarrier lo hi) :=
    actualLinearReceiving_same_point_smooth_both_ways knProductToPublishedModel
  obtain ⟨F,B⟩:=kn_actual_same_signed_collar_transition_smooth P ε lo hi hl hh
  constructor
  · intro p hp
    have A : ContMDiffAt I I ∞ e p := F.contMDiffAt (e.open_source.mem_nhds hp)
    exact ((EF.contMDiffAt.comp p A).comp p CB.contMDiffAt).contMDiffWithinAt
  · intro p hp
    have A : ContMDiffAt I I ∞ e.symm p := B.contMDiffAt (e.open_target.mem_nhds hp)
    exact ((CF.contMDiffAt.comp p A).comp p EB.contMDiffAt).contMDiffWithinAt

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_overlap_smooth_in_the_same_published_tangent_atlas
