import C30RTod5TheSameTrueOldRegularPositiveHalfGraphPaysTheFullNativeWeakMaximalLawDirectlyFromTheAlreadySolvedPhysicalSection
import C30RTod5TheSameActualReflectedFiniteGraphHasIntegrablePhysicalWeakFluxAndSourceOnEveryOneOfItsGenuineSignedRoomsR4

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak C30RSeatEnds
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel

/-- The same actual positive graph is smooth on both open sides of its
odd extension, without asserting a derivative at the seam. One
already measured compact native chamber gives all flux/source
bounds and the genuine off-seam differentiability needed by weak
reflection. -/
theorem c30rTod5_the_same_positive_physical_half_and_its_measured_native_jet_chamber_supply_all_flux_and_time_source_prices_for_weak_reflection
    (G:Cov2)(O:Set V)(Oo:IsOpen O)(Oinv:MapsTo actualGraphFaceReflect O O)
    (b:V→ℝ)(bC:ContDiffOn ℝ ∞ b (O∩actualGraphFaceHalf))
    (K:Set ActualGraphFullJet)(J:Opens ActualGraphFullJet)
    (Kc:IsCompact K)(KJ:K⊆J)(jK:∀x∈O,actualGraphOddJet b x∈K)
    (fC:∀i:Ix4,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) J)
    (sC:ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) J):
    let F:=fun i:Ix4=>(actualGraphVerticalFrozenJetFlux G i)∘actualGraphOddJet b
    let S:=(actualGraphVerticalOriginalLowerSource G)∘actualGraphOddJet b
    (∀i:Ix4,ContinuousOn (F i) (O∩{x:V|x 0≠0})) ∧
    ContinuousOn S (O∩{x:V|x 0≠0}) ∧
    (∀x∈O,∀i:Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphOddJet b x)) ∧
    ∃A≥0,(∀i:Ix4,∀x∈O,|F i x|≤A) ∧ (∀x∈O,|S x|≤A):=by
  intro F S
  let u:=actualGraphOddExtension b
  let P:=O∩{x:V|x 0≠0}
  have coord:Continuous (fun x:V=>x 0):=PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0
  have po:IsOpen actualGraphFaceHalf:=isOpen_lt continuous_const coord
  have no:IsOpen {x:V|x 0<0}:=isOpen_lt coord continuous_const
  have Po:IsOpen P:=Oo.inter (isClosed_singleton.isOpen_compl.preimage coord)
  have smooth (x:V)(hx:x∈P):ContDiffAt ℝ ∞ u x:=by
    have dx:x 0≠0:=hx.2
    rcases lt_or_gt_of_ne dx with hn|hp
    · let R:=actualGraphFaceReflect
      have Rpos:0<R x 0:=by rw [actualGraphFaceReflect_normal];exact neg_pos.mpr hn
      have inp:R x∈O∩actualGraphFaceHalf:=⟨Oinv hx.1,Rpos⟩
      have rC:ContDiffAt ℝ ∞ (fun t:V=>R t) x:=
        R.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt
      have q:ContDiffAt ℝ ∞ (fun t:V=> -b (R t)) x:=
        ((bC.contDiffAt ((Oo.inter po).mem_nhds inp)).comp x rC).neg
      have eq:u=ᶠ[𝓝 x](fun t:V=> -b (R t)):=
        (no.eventually_mem hn).mono (fun y hy=>ite_eq_right (not_le.mpr hy))
      exact q.congr_of_eventuallyEq eq
    · have q:ContDiffAt ℝ ∞ b x:=bC.contDiffAt ((Oo.inter po).mem_nhds ⟨hx.1,hp⟩)
      have eq:u=ᶠ[𝓝 x]b:=(po.eventually_mem hp).mono (fun y hy=>ite_eq_left (le_of_lt (show 0<y 0 from hy)))
      exact q.congr_of_eventuallyEq eq
  let Q:Opens V:=⟨P,Po⟩
  have hC:ContDiffOn ℝ 2 u Q:=fun x hx=>((smooth x hx).of_le (by simp)).contDiffWithinAt
  have jc:=actualGraph_true_jet_C1_of_original_C2 Q u hC
  have same:actualGraphOddJet b=actualGraphFullJetDisplay u:=
    funext (c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height b)
  have ff(i:Ix4):ContinuousOn (F i) P:=by
    have h:MapsTo (actualGraphOddJet b) P J:=fun x hx=>KJ (jK x hx.1)
    have jct:ContinuousOn (actualGraphOddJet b) P:=by rw [same];exact jc.continuousOn
    exact (fC i).continuousOn.comp jct h
  have fs:ContinuousOn S P:=by
    have h:MapsTo (actualGraphOddJet b) P J:=fun x hx=>KJ (jK x hx.1)
    have jct:ContinuousOn (actualGraphOddJet b) P:=by rw [same];exact jc.continuousOn
    exact sC.continuousOn.comp jct h
  have der(x:V)(hx:x∈O)(i:Ix4):DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphOddJet b x):=
    ((fC i).contDiffAt (J.isOpen.mem_nhds (KJ (jK x hx)))).differentiableAt (by simp)
  have bd(f:ActualGraphFullJet→ℝ)(fc:ContinuousOn f J):∃A≥0,∀x∈O,|(f∘actualGraphOddJet b) x|≤A:=by
    obtain ⟨a,h⟩:=Kc.bddAbove_image (fc.abs.mono KJ)
    exact ⟨max 0 a,le_max_left _ _,fun x hx=>(h (mem_image_of_mem _ (jK x hx))).trans (le_max_right _ _)⟩
  choose C C0 cb using fun i:Ix4=>bd (actualGraphVerticalFrozenJetFlux G i) (fC i).continuousOn
  obtain ⟨D,D0,db⟩:=bd (actualGraphVerticalOriginalLowerSource G) sC.continuousOn
  let A:=D+∑i:Ix4,C i
  have sh:0≤∑i:Ix4,C i:=Finset.sum_nonneg (fun i _=>C0 i)
  refine ⟨ff,fs,der,A,add_nonneg D0 sh,?_,?_⟩
  · intro i x hx
    have h:C i≤∑j:Ix4,C j:=Finset.single_le_sum (fun j _=>C0 j) (Finset.mem_univ i)
    exact (cb i x hx).trans (h.trans (le_add_of_nonneg_left D0))
  · intro x hx
    exact (db x hx).trans (le_add_of_nonneg_right sh)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_physical_half_and_its_measured_native_jet_chamber_supply_all_flux_and_time_source_prices_for_weak_reflection
