import TOD2_FORWARD_KN_ACTUAL_THE_ZERO_GENUINE_FIRST_ROTATED_MAXWELL_FIELD_AND_THE_MARKED_OUTER_LIMIT_CHOOSE_THE_ORIGINAL_ELECTROMAGNETIC_PARAMETER_ON_EVERY_SOURCE_CHART_M40
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Use two stereographic rooms for a horizon two-sphere. Local
primitives differing locally by a constant on their connected overlap
glue to one continuous function on the compact physical sheet.
Its extreme is on one of the actual rooms, not an added pole read. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem kn_actual_two_original_angular_potentials_glue_on_one_connected_overlap_and_attain_a_true_local_maximum_in_at_least_one_room
    {B:Type*} [TopologicalSpace B] [CompactSpace B] [Nonempty B] (U V:Set B) (ou:IsOpen U) (ov:IsOpen V)
    (cover:∀z:B,z∈U∨z∈V) (non:(U∩V).Nonempty) (conn:IsPreconnected (U∩V)) (f g:B→ℝ)
    (cf:ContinuousOn f U) (cg:ContinuousOn g V)
    (germ:∀x∈U∩V,(fun z=>f z-g z)=ᶠ[𝓝 x](fun _=>f x-g x)):
    ∃c:ℝ,∃F:B→ℝ,Continuous F ∧ EqOn F f U ∧ EqOn F (fun z=>g z+c) V ∧
      ∃z:B,(z∈U∧IsLocalMax f z)∨(z∈V∧IsLocalMax g z) := by
  classical
  let I:=U∩V
  let _:PreconnectedSpace I:=isPreconnected_iff_preconnectedSpace.mp conn
  obtain ⟨o,ho⟩:=non
  let c:=f o-g o
  let h:=fun z:I=>f z.val-g z.val
  have loc:IsLocallyConstant h:=(IsLocallyConstant.iff_eventually_eq h).mpr (fun z=>
    (germ z.val z.property).comp_tendsto continuous_subtype_val.continuousAt)
  have shift (x:B) (hx:x∈I):f x=g x+c:=by
    have e:=loc.apply_eq_of_preconnectedSpace (⟨x,hx⟩:I) (⟨o,ho⟩:I)
    change f x-g x=f o-g o at e
    dsimp only [c]
    linarith only [e]
  let F:=fun z:B=>if z∈U then f z else g z+c
  have eu (x:B) (hx:x∈U):F=ᶠ[𝓝 x] f:=(ou.eventually_mem hx).mono (fun _ hz=>ite_eq_left hz)
  have ev (x:B) (hx:x∈V):F=ᶠ[𝓝 x](fun z=>g z+c):=by
    filter_upwards [ov.eventually_mem hx] with z hz
    by_cases hU:z∈U
    · exact (ite_eq_left hU).trans (shift z ⟨hU,hz⟩)
    · exact ite_eq_right hU
  have cs:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>by
    rcases cover x with hx|hx
    · exact (cf.continuousAt (ou.mem_nhds hx)).congr (eu x hx).symm
    · exact ((cg.continuousAt (ov.mem_nhds hx)).add continuousAt_const).congr (ev x hx).symm)
  obtain ⟨z,_,mx⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty:(Set.univ:Set B).Nonempty) cs.continuousOn
  have high:∀y:B,F y≤F z:=fun y=>mx (Set.mem_univ y)
  refine ⟨c,F,cs,fun x hx=>(eu x hx).self_of_nhds,fun x hx=>(ev x hx).self_of_nhds,z,?_⟩
  rcases cover z with hz|hz
  · left
    refine ⟨hz,?_⟩
    filter_upwards [eu z hz] with y hy
    rw [←hy,←(eu z hz).self_of_nhds]
    exact high y
  · right
    refine ⟨hz,?_⟩
    filter_upwards [ev z hz] with y hy
    have e:=high y
    rw [hy,(ev z hz).self_of_nhds] at e
    linarith only [e]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_original_angular_potentials_glue_on_one_connected_overlap_and_attain_a_true_local_maximum_in_at_least_one_room
