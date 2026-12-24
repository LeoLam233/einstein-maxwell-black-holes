import TOD2_REALIZATION_KN_ACTUAL_BL_PHYSICAL_RADIAL_TIMELIKE_PIECE_R8

/-! Actual two-way chronological communication in the unchanged BL
manifold, with each far endpoint in the same original radial tail. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
local notation "E" => SpaceTimeModel

theorem kn_actual_original_BL_every_point_communicates_both_ways_with_each_far_tail
    (P:Parameters) (R:ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀x:KNExteriorCarrier P,
      let A : Set (KNExteriorCarrier P):={y|R<y.2.1.val}
      x∈chronoPast (knActualNativeBLMetric P) (knActualNativeBLObserver P) A ∧
      x∈chronoFuture (knActualNativeBLMetric P) (knActualNativeBLObserver P) A := by
  let X:=KNExteriorCarrier P
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀x:X,
    let A : Set X:={y|R<y.2.1.val}
    x∈chronoPast (knActualNativeBLMetric P) (knActualNativeBLObserver P) A ∧
    x∈chronoFuture (knActualNativeBLMetric P) (knActualNativeBLObserver P) A
  intro x A
  let r:=max R (outer P)+1
  have rR : R<r:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rp : outer P<r:=(le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨f,f0,f1,Tf,Nf,hf⟩:=
    kn_actual_original_BL_true_radial_path_has_future_timelike_piece P x.2.1.val r 0 x.1
      x.2.1.property rp x.2.2
  obtain ⟨b,b0,b1,Tb,Nb,hb⟩:=
    kn_actual_original_BL_true_radial_path_has_future_timelike_piece P r x.2.1.val 1 x.1
      rp x.2.1.property x.2.2
  have Ef : f 0=x:=Prod.ext Tf (Prod.ext (Subtype.ext f0) Nf)
  have Eb : b 1=x:=Prod.ext Tb (Prod.ext (Subtype.ext b1) Nb)
  refine ⟨⟨f 1,?_,?_⟩,⟨b 0,?_,?_⟩⟩
  · change R<(f 1).2.1.val
    exact f1.symm ▸ rR
  · exact Ef ▸ Relation.TransGen.single hf
  · change R<(b 0).2.1.val
    exact b0.symm ▸ rR
  · exact Eb ▸ Relation.TransGen.single hb

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_BL_every_point_communicates_both_ways_with_each_far_tail
