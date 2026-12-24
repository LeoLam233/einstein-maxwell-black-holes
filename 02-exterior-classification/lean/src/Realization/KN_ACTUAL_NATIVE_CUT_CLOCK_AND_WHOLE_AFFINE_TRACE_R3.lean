import TOD2_REALIZATION_KN_ACTUAL_SMOOTH_HORIZON_CUT_AND_OPPOSITE_ESCAPE_R4
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_ONLY_INGOING_NATIVE_ATLAS

/-! One unchanged normalized Boyer--Lindquist time at infinity, and
the exact same original ingoing affine time on the entire collar overlap. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue ConverseCut
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def knActualOriginalCutRadial (P:Parameters) (ρ:ℝ) (hρ:0<ρ) (r:ℝ) : ℝ :=
  actualOuterNormalizedRadialCorrection (actualKNCutRadialBump P ρ hρ)
    (fun r=>1*(radialA P r/radialDelta P r-1)) (outer P+2*ρ) r

def knActualOriginalExteriorCutClock (P:Parameters) (ρ:ℝ) (hρ:0<ρ)
    (x:KNExteriorCarrier P) : ℝ :=
  x.1+knActualOriginalCutRadial P ρ hρ x.2.1.val

theorem kn_actual_original_cut_radial_all_time_reads
    (P:Parameters) (ρ:ℝ) (hρ:0<ρ) :
    let W:=knActualOriginalCutRadial P ρ hρ
    ContDiffOn ℝ ∞ W (Ioi (outer P)) ∧
    (∀r≥outer P+2*ρ,W r=0) ∧
    (∀r>outer P,HasDerivAt W
      (knCutoffRadialTimeCoefficient P 1 (actualKNCutRadialBump P ρ hρ r) r) r) ∧
    ∃c:ℝ,∀r∈Ioo (outer P) (outer P+ρ),∀t:ℝ,
      t+W r=t+originalKNExteriorClockCorrection P r-c-(r-outer P) := by
  intro W
  have H2 : (1:ℝ)^2=1:=by norm_num
  obtain ⟨D,Z,_,c,C⟩ := kn_actual_original_signed_cut_clock_global P 1 ρ 0 H2 hρ
  refine ⟨kn_actual_original_cut_clock_is_smooth_off_root P 1 ρ H2 hρ,Z,D,c,?_⟩
  intro r hr t
  have Q := C r hr (-W r) (show -W r+W r=0 from neg_add_cancel _)
  change -W r+1*originalKNExteriorClockCorrection P r=c+1*(r-outer P) at Q
  linarith only [Q]

theorem kn_actual_original_exterior_cut_clock_smooth
    (P:Parameters) (ρ:ℝ) (hρ:0<ρ) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P):=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ContMDiff STModel RModel ∞ (knActualOriginalExteriorCutClock P ρ hρ) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P):=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNExteriorCarrier P):=
    kn_actual_exterior_carrier_manifold P
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P):=
    actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  have W := (kn_actual_original_cut_radial_all_time_reads P ρ hρ).1
  have S := kn_actual_native_observations_smooth_in_published_atlas P
  have T := S 0
  have R := S (Fin.succ (0:Fin 4))
  have Comp : ContMDiff STModel RModel ∞
      (fun x:KNExteriorCarrier P=>knActualOriginalCutRadial P ρ hρ x.2.1.val) := by
    intro x
    apply ((W.contDiffAt (isOpen_Ioi.mem_nhds x.2.1.property)).contMDiffAt).comp x R.contMDiffAt
  exact T.add Comp

theorem kn_actual_original_exterior_cut_clock_matches_whole_ingress
    (P:Parameters) (lo hi ρ:ℝ) (hl:lo<outer P) (hh:outer P<hi) (hρ:0<ρ)
    (hhi:hi≤outer P+ρ) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    ∃c:ℝ,∀x∈(e ()).source,
      knActualOriginalExteriorCutClock P ρ hρ ((e ()) x)
        =x.1-c-(x.2.1.val-outer P) := by
  intro e
  obtain ⟨_,_,_,c,C⟩:=kn_actual_original_cut_radial_all_time_reads P ρ hρ
  refine ⟨c,?_⟩
  intro x X
  have Hx : outer P<x.2.1.val:=X
  have HR:=kn_spherical_transition_same_original_radius P (knOriginalOnlyIngoingSign ()) lo hi hl hh x X
  change ((e ()) x).2.1.val=x.2.1.val at HR
  unfold knActualOriginalExteriorCutClock
  rw [HR,C x.2.1.val ⟨Hx,x.2.1.property.2.trans_le hhi⟩]
  change (x.1-1*originalKNExteriorClockCorrection P x.2.1.val)+
    originalKNExteriorClockCorrection P x.2.1.val-c-(x.2.1.val-outer P)=_
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_cut_radial_all_time_reads
#print axioms EMClassification.KNConverse.kn_actual_original_exterior_cut_clock_smooth
#print axioms EMClassification.KNConverse.kn_actual_original_exterior_cut_clock_matches_whole_ingress
