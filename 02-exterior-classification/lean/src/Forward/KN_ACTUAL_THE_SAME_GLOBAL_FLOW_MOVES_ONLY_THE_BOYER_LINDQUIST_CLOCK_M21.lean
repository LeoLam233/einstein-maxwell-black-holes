import TOD2_FORWARD_KN_ACTUAL_PUBLISHED_MATCH_GIVES_SAME_PHYSICAL_CHART_AND_CO_FINAL_BL_END_M16
import TOD2_FORWARD_KN_ACTUAL_CONSTANT_STATIONARY_OBSERVATION_INTEGRATES_ON_THE_TRUE_GLOBAL_FLOW_M18

/-! Full affine conjugacy for every KN matching on the whole sky.
The radius and all three Cartesian unit-sky components stay on the
same original orbit; no local azimuth or polar branch is chosen. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_matched_BL_chart_translates_the_clock_and_preserves_every_physical_radius_and_direction
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ)
    (C:ActualKNForwardMatchedPair H p α θ) (α0:α≠0) (x:M) (X:x∈H.outside) (t:ℝ) :
    C.toFun (H.flow.eval t x)=((C.toFun x).1+t/α,(C.toFun x).2) := by
  let obs:=actualPublishedKNSlotObservations
  let val:Fin 5→ℝ:=Fin.cases 1 (fun _=>0)
  have step (i:Fin 5):
      obs i (C.toFun (H.flow.eval t x))=obs i (C.toFun x)+(t/α)*val i:=by
    have rep:ContMDiff KNLocalModel RModel ∞ (obs i):=kn_actual_all_five_published_stationary_observations_are_smooth_at_every_sky_point i
    apply kn_actual_original_complete_stationary_flow_integrates_any_affine_real_observation H α (val i) α0
      (obs i∘C.toFun) (rep.comp_contMDiffOn C.smooth) _ x X t
    intro y Y
    let u:=mfderiv STModel KNLocalModel C.toFun y (α • H.T y)
    obtain ⟨_,st,_,_⟩:=C.read y Y
    have same:KNslots (C.toFun y) u=(1,0,0):=st
    have dc:MDifferentiableAt STModel KNLocalModel C.toFun y:=
      (C.smooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds Y)).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply y (rep.contMDiffAt.mdifferentiableAt (by simp)) dc]
    have d:=kn_actual_published_five_observations_own_exact_KNslots (C.toFun y) u
    change mfderiv KNLocalModel RModel (obs i) (C.toFun y) u=val i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun b=>?_) j) i
    · exact d.1.symm.trans (congrArg Prod.fst same)
    · exact d.2.1.symm.trans (congrArg (fun w:Slot=>w.2.1) same)
    · exact (d.2.2 b).symm.trans (congrArg (fun w:Slot=>w.2.2 b) same)
  apply Prod.ext
  · simpa [obs,actualPublishedKNSlotObservations,val] using step 0
  · apply Prod.ext
    · have q:=step ((0:Fin 4).succ)
      change (C.toFun (H.flow.eval t x)).2.1=(C.toFun x).2.1+(t/α)*(0:ℝ) at q
      simpa only [mul_zero,add_zero] using q
    · apply Subtype.ext
      ext i
      simpa [obs,actualPublishedKNSlotObservations,val] using step i.succ.succ

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_matched_BL_chart_translates_the_clock_and_preserves_every_physical_radius_and_direction
