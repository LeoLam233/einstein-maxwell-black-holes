
import TOD2_REALIZATION_KN_ACTUAL_SPHERE_COORDINATES_SMOOTH_R3
import TOD2_REALIZATION_KN_ACTUAL_PRODUCT_ATLAS_TUPLE_READ_R2
import TOD2_REALIZATION_ACTUAL_LINEAR_RECEIVING_SMOOTH_IDENTITY
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_OBSERVATIONS_R2

/-! Each true observable is smooth in the published chart by direct
readback on the true product chart. There is no assumption that the
source is covered by one Euclidean polar chart. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

abbrev KNTrueOpenProduct (U:Opens ℝ) := ℝ×U×KNUnitDirection

def knGenuineProductObservations (U:Opens ℝ) (i:Fin 5) (z:KNTrueOpenProduct U) : ℝ :=
  knActualNativeObservable z.1 z.2.1.val z.2.2.val i

theorem kn_actual_open_product_observations_smooth_in_same_atlas (U:Opens ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
    let _ : ChartedSpace SpaceTimeModel (KNTrueOpenProduct U) := actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀i:Fin 5,ContMDiff STModel RModel ∞ (knGenuineProductObservations U i) := by
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U) := knActualCarrierCharts U
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNTrueOpenProduct U) :=
    kn_actual_original_carrier_smooth U
  let _ : ChartedSpace SpaceTimeModel (KNTrueOpenProduct U) := actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNTrueOpenProduct U) :=
    actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀i:Fin 5,ContMDiff STModel RModel ∞ (knGenuineProductObservations U i)
  intro i p
  let e:=chartAt SpaceTimeModel p
  have ep : p∈e.source := mem_chart_source _ _
  have ec : ContMDiffAt STModel STModel ∞ e p :=
    (contMDiffOn_chart (I:=STModel) (x:=p)).contMDiffAt (e.open_source.mem_nhds ep)
  let q:=knProductToPublishedModel.symm
  obtain ⟨j,b,hs,E⟩:=knActualProduct_chart_reads_original_tuple U p
  let a:=knActualSphereHemisphereChart j b
  have read (x:KNTrueOpenProduct U) : q (e x)=(x.1,x.2.1.val,a x.2.2) := by
    change knProductToPublishedModel.symm (knProductToPublishedModel (chartAt KNFourProductModel p x))=_
    exact (knProductToPublishedModel.symm_apply_apply _).trans (E x)
  have Ct : ContMDiffAt STModel RModel ∞ (knGenuineProductObservations U 0) p := by
    have C : ContDiffAt ℝ ∞ (fun z:SpaceTimeModel=>(q z).1) (e p) := q.contDiff.contDiffAt.fst
    apply (C.contMDiffAt.comp p ec).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun x=>(congrArg Prod.fst (read x)).symm)
  have Cr : ContMDiffAt STModel RModel ∞ (knGenuineProductObservations U 1) p := by
    have C : ContDiffAt ℝ ∞ (fun z:SpaceTimeModel=>(q z).2.1) (e p) := q.contDiff.contDiffAt.snd.fst
    apply (C.contMDiffAt.comp p ec).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun x=>(congrArg (fun a:KNFourProductModel=>a.2.1) (read x)).symm)
  have Cs (k:Fin 3) : ContMDiffAt STModel RModel ∞ (knGenuineProductObservations U k.succ.succ) p := by
    let Q := fun z:SpaceTimeModel=>(q z).2.2
    have qC : ContDiffAt ℝ ∞ Q (e p) := q.contDiff.contDiffAt.snd.snd
    have hQ : Q (e p)∈a.target := by unfold Q; rw [read]; exact a.map_source hs
    have c := (kn_actual_sphere_native_inverse_components_are_smooth j k b).contDiffAt (a.open_target.mem_nhds hQ)
    have comp : ContDiffAt ℝ ∞ (fun z=>(a.symm (Q z)).val k) (e p) := c.comp (e p) qC
    apply (comp.contMDiffAt.comp p ec).congr_of_eventuallyEq
    have cc : Continuous (fun x:KNTrueOpenProduct U=>x.2.2) := continuous_snd.comp continuous_snd
    filter_upwards [cc.continuousAt.eventually (a.open_source.mem_nhds hs)] with x hx
    change x.2.2.val k=(a.symm ((q (e x)).2.2)).val k
    rw [read,a.left_inv hx]
  fin_cases i
  · exact Ct
  · exact Cr
  · exact Cs 0
  · exact Cs 1
  · exact Cs 2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_open_product_observations_smooth_in_same_atlas
