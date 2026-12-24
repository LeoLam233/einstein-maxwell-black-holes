import TOD2_REALIZATION_KN_ACTUAL_PUBLIC_STAR_EQUALS_NATIVE_MAGNETIC_PENCIL_R3_M5
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_DELTA_AND_DET_R2
import TOD2_CORNER_GNC_ACTUAL_CLOSED_OVERLAP_PRODUCES_OWN_ONTO_R2

/-! No polar coordinate inversion at an axis. Nondegeneracy of the
true global Cartesian metric and the metric pullback in the same
positive KN frame force its five physical slots to separate vectors. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace WedgeEdge
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel

theorem kn_actual_five_public_slots_are_injective_at_every_true_exterior_point
    (p:KNParameters) (y:KNCarrier) (hy:y∈KNregion p) : Injective (KNslots y) := by
  let P:=p.toPhysicalConverse
  let U:=knActualShiftedFourCartesianOpen P
  let V:=knActualPublishedKNOpen p
  let c:=(knActualCartesianWrite P).symm.trans (knActualPublishedBLRead p)
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  have inj (z:U):Injective (KNslots (c z).val):=by
    let J:=mfderiv STModel KNLocalModel ((Subtype.val:V→KNCarrier)∘c) z
    obtain ⟨B,eqB,_,_⟩:=kn_actual_published_Cartesian_frame_has_exact_slots_and_positive_orientation p z
    change B.toContinuousLinearMap=J at eqB
    have ib (u:TangentSpace KNLocalModel (c z).val):J (B.symm u)=u:=
      (congrArg (fun f:E→L[ℝ]TangentSpace KNLocalModel (c z).val=>f (B.symm u)) eqB.symm).trans (B.apply_symm_apply u)
    intro u v same
    apply B.symm.injective
    let G:=knActualCompactWrittenMetric P
    apply gnc_actual_nondegenerate_written_metric_detects_same_right_vector G z.val
      (kn_actual_same_Cartesian_written_metric_true_det_negative P z).ne
    intro w
    have a:=(kn_actual_native_Cartesian_full_public_metric_electric_and_star_point p z w (B.symm u)).1
    have b:=(kn_actual_native_Cartesian_full_public_metric_electric_and_star_point p z w (B.symm v)).1
    change p.metric (KNchartPoint p (c z).property) (KNslots (c z).val (J w)) (KNslots (c z).val (J (B.symm u)))=_ at a
    change p.metric (KNchartPoint p (c z).property) (KNslots (c z).val (J w)) (KNslots (c z).val (J (B.symm v)))=_ at b
    rw [ib,same] at a
    rw [ib] at b
    exact a.symm.trans b
  let z:=c.symm (⟨y,hy⟩:V)
  have y₁:(c z).val=y:=congrArg Subtype.val (c.apply_symm_apply (⟨y,hy⟩:V))
  exact y₁ ▸ inj z

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_five_public_slots_are_injective_at_every_true_exterior_point
