import TOD2_REALIZATION_KN_ACTUAL_BOTH_COLLARS_SMOOTH_GLUE_R6
import TOD2_REALIZATION_ORIGINAL_COLLAR_GLUE_SECOND_COUNTABLE
import TOD2_REALIZATION_ACTUAL_SIGNED_GLUE_SEPARATION_R5

/-! The precise §9 converse uses just the original ingoing
whole-sphere chart at the outer root. The actual exterior,
overlap, and native topology are unchanged. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace Topology ConverseGlue
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

def knOriginalOnlyIngoingSign (_:Unit) : ℝ := 1

abbrev knOriginalOnlyIngoingTransitions (P:Parameters) (lo hi:ℝ)
    (hl:lo<outer P) (hh:outer P<hi) :
    Unit→OpenPartialHomeomorph (KNSignedCollarCarrier lo hi) (KNExteriorCarrier P) :=
  fun i=>knOriginalSphericalCollarTransition P (knOriginalOnlyIngoingSign i) lo hi hl hh

theorem kn_original_same_ingoing_only_gluing_is_Hausdorff_second_countable
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    T2Space (Space e)∧SecondCountableTopology (Space e) := by
  intro e
  let X:=KNExteriorCarrier P
  let K:=KNSignedCollarCarrier lo hi
  let r:=fun x:X=>x.2.1.val-outer P
  let R:=fun c:K=>c.2.1.val-outer P
  have xC : Continuous r:=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const
  have kC : Continuous R:=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const
  refine ⟨original_collar_gluing_isHausdorff e ?_ ?_,original_glue_actual_second_countable e⟩
  · intro i c C x
    have xp : 0<r x:=sub_pos.mpr x.2.1.property
    have cp : R c≤0:=sub_nonpos.mpr (not_lt.mp C)
    refine original_collar_separates_actual_exterior_point (e i) r R x c xp cp xC kC ?_
    intro c C
    exact congrArg (fun q:ℝ=>q-outer P)
      (kn_spherical_transition_same_original_radius P (knOriginalOnlyIngoingSign i) lo hi hl hh c C)
  · intro i j H
    exact (H (Subsingleton.elim i j)).elim

theorem kn_actual_original_only_ingoing_physical_glue_smooth
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let X := KNExteriorCarrier P
    let K := KNSignedCollarCarrier lo hi
    let e := knOriginalOnlyIngoingTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X := knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K := knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e) := originalGluedChartedSpace e
    IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (Space e) := by
  let X := KNExteriorCarrier P
  let K := KNSignedCollarCarrier lo hi
  let e := knOriginalOnlyIngoingTransitions P lo hi hl hh
  let I := modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X := knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K := knActualSignedProductCharts lo hi
  let _ : IsManifold I ∞ X := kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K := kn_actual_signed_carrier_manifold lo hi
  exact original_glued_actual_smooth_manifold e
    (fun i=>(kn_actual_same_signed_collar_transition_smooth P (knOriginalOnlyIngoingSign i) lo hi hl hh).1)
    (fun i=>(kn_actual_same_signed_collar_transition_smooth P (knOriginalOnlyIngoingSign i) lo hi hl hh).2)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_same_ingoing_only_gluing_is_Hausdorff_second_countable
#print axioms EMClassification.KNConverse.kn_actual_original_only_ingoing_physical_glue_smooth
