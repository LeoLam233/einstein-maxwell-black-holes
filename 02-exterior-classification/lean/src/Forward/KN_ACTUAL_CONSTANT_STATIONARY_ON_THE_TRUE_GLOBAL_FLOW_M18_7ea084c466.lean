import integration_tod3.RecoveryActualMatchingMPChartReadsTrueRawHarmonicDevelopedOrbit
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_BL_MODEL_READS_TRUE_FIVE_SLOTS_R5

/-! A scalar observed through the actual complete flow, on the
original stationary exterior alone. In particular this is valid for
each embedded angular component on the *whole* sphere, including its
axes; it is not necessary to integrate polar-coordinate curves. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
local notation "SkyModel" => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_original_complete_stationary_flow_integrates_any_affine_real_observation
    (H:ClassificationInput (M:=M) (S:=S)) (α a:ℝ) (α0:α≠0) (o:M→ℝ)
    (sm:ContMDiffOn STModel RModel ∞ o H.outside)
    (price:∀x∈H.outside,mfderiv STModel RModel o x (α • H.T x)=a)
    (x:M) (X:x∈H.outside) (t:ℝ) :
    o (H.flow.eval t x)=o x+(t/α)*a := by
  let c:ℝ→M:=fun s=>H.flow.eval s x
  let g:=o∘c
  let f:=fun s:ℝ=>g s-s*(a/α)
  have ins (s:ℝ):c s∈H.outside:=H.outside_stationary s X
  have d (s:ℝ):HasDerivAt f 0 s:=by
    have co:MDifferentiableAt STModel RModel o (c s):=(sm.contMDiffAt (H.actualOutside_isOpen.mem_nhds (ins s))).mdifferentiableAt (by simp)
    have dc:MDifferentiableAt RModel STModel c s:=(H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
    have dg:DifferentiableAt ℝ g s:=(co.comp s dc).differentiableAt
    let J:E→L[ℝ]ℝ:=mfderiv STModel RModel o (c s)
    have j:fderiv ℝ g s 1=J (H.T (c s)):=by
      change fderiv ℝ (o∘c) s 1=_
      rw [←mfderiv_eq_fderiv,mfderiv_comp s co dc]
      change J (velocity c s)=J (H.T (c s))
      rw [(H.complete_generator x).2 s]
    have h:α*(J (H.T (c s)):ℝ)=a:=(J.map_smul α (H.T (c s))).symm.trans (price _ (ins s))
    have q:(J (H.T (c s)):ℝ)=a/α:=(eq_div_iff α0).mpr ((mul_comm _ _).trans h)
    have g₁:=dg.hasFDerivAt.hasDerivAt
    change HasDerivAt g (fderiv ℝ g s 1) s at g₁
    have g₂:HasDerivAt g (a/α) s:=(j.trans q) ▸ g₁
    have ds:HasDerivAt (fun u:ℝ=>u*(a/α)) (a/α) s:=by simpa using (hasDerivAt_id s).mul_const (a/α)
    have dd:=g₂.sub ds
    change HasDerivAt f (a/α-a/α) s at dd
    rwa [sub_self] at dd
  have cmp:f t=f 0:=isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _=>(d s).differentiableAt.differentiableWithinAt) (fun s _=>(d s).deriv) (mem_univ t) (mem_univ 0)
  change o (H.flow.eval t x)-t*(a/α)=o (H.flow.eval 0 x)-0*(a/α) at cmp
  rw [H.flow.zero,zero_mul,sub_zero] at cmp
  calc _ = o x + t*(a/α) := by linarith only [cmp]
       _ = _ := by ring

theorem kn_actual_all_five_published_stationary_observations_are_smooth_at_every_sky_point
    (i:Fin 5) : ContMDiff KNLocalModel RModel ∞ (actualPublishedKNSlotObservations i) := by
  let _ : Fact (Module.finrank ℝ SpaceModel=2+1):=⟨by simp⟩
  have t:ContMDiff KNLocalModel RModel ∞ (fun y:KNCarrier=>y.1):=contMDiff_fst
  have r:ContMDiff KNLocalModel RModel ∞ (fun y:KNCarrier=>y.2.1):=contMDiff_fst.comp contMDiff_snd
  have n:ContMDiff KNLocalModel CutModel ∞ (fun y:KNCarrier=>y.2.2.val):=
    (contMDiff_coe_sphere : ContMDiff SkyModel CutModel ∞ (Subtype.val:KNsky→SpaceModel)).comp
      (contMDiff_snd.comp contMDiff_snd)
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun b=>?_) j) i
  · exact t
  · exact r
  · let q:SpaceModel→L[ℝ]ℝ:=EuclideanSpace.proj b
    exact q.contDiff.contMDiff.comp n

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_complete_stationary_flow_integrates_any_affine_real_observation
#print axioms EMClassification.KNConverse.kn_actual_all_five_published_stationary_observations_are_smooth_at_every_sky_point
