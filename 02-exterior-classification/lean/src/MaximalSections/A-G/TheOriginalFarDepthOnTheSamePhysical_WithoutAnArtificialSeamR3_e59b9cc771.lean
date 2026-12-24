import C30RTod5TheActualMeasuredAngularBodyProducesItsOwnFinitePartitionInsideTheTrueUnitSquares
import C30RTod5TheActualSignedFilledEndHasOnlyItsTwoOriginalReferenceSpheresAsPossibleComparisonBoundary

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q X I Y:Type*}[TopologicalSpace Q][TopologicalSpace X][TopologicalSpace Y]
  [ChartedSpace SpaceModel X][IsManifold CutModel ∞ X][T2Space X][SecondCountableTopology X]

set_option maxHeartbeats 0 in
/-- The cutoff for the true far annular energy test is obtained from
two actual closed depths on the very same filled physical double.
It is flat near the outer join, so the function does not require
the original depth to be differentiable on a reflected seam. -/
theorem c30rTod5_two_literal_original_depths_give_one_smooth_padded_outer_test_height_on_the_same_actual_filling
    (C:ActualGraphNativeLogClockCollars Q I)(i:I)(e:OpenPartialHomeomorph Q (ℝ×Y))
    (source:(C.room i:Set Q)=e.source)(depth:C.depth i=(fun z=>(e z).1))
    (q:X→Q)(qc:Continuous q)(a b:ℝ)(aC:C.start i≤a)(ab:a<b)
    (u:X→ℝ)(us:ContMDiff CutModel RModel ∞ u)(B:ℝ)(B0:0≤B)
    (pad:∀x,q x∈e.source→(e (q x)).1∈Icc a b→|u x|≤B):
    ∃ v:X→ℝ,ContMDiff CutModel RModel ∞ v ∧
      (∀x,q x∈e.source→b≤(e (q x)).1→v=ᶠ[𝓝 x] u) ∧
      (∀x,q x∉e.source ∨ (e (q x)).1<b→|v x|≤B) ∧
      (∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u) := by
  let A: Set X:={x | q x∈e.source ∧ a≤(e (q x)).1}
  let D: Set X:={x | q x∈e.source ∧ b≤(e (q x)).1}
  let O: Set X:={x | q x∈e.source ∧ a<(e (q x)).1}
  have closed(s:ℝ)(ss:C.start i≤s):
      IsClosed ({x:X | q x∈e.source ∧ s≤(e (q x)).1}:Set X):=by
    have h:=C.closedHigh i s ss
    rw [source,depth] at h
    exact h.preimage qc
  have DC:IsClosed D:=closed b (aC.trans ab.le)
  have Oo:IsOpen O:=
    (e.continuousOn.fst.isOpen_inter_preimage e.open_source isOpen_Ioi).preimage qc
  have OA:O⊆A:=fun x X=>⟨X.1,X.2.le⟩
  have DO:D⊆O:=fun x X=>⟨X.1,ab.trans_le X.2⟩
  have Di:D⊆interior A:=DO.trans (interior_maximal OA Oo)
  letI:LocallyCompactSpace X:=ChartedSpace.locallyCompactSpace SpaceModel X
  obtain ⟨χ,one,off,unit⟩:=
    exists_contMDiffMap_one_nhds_of_subset_interior CutModel (n:=(⊤:ENat)) DC Di
  let v:=fun x=>χ x*u x
  have read(x:X)(Xx:x∈D):v=ᶠ[𝓝 x] u:=by
    have h:∀ᶠ w in 𝓝 x,χ w=1:=by
      change {w:X | χ w=1} ∈ 𝓝 x
      exact one ⟨x,Xx,rfl⟩
    filter_upwards [h] with w W
    exact by simp [v,W]
  have low(x:X)(Xx:x∉D):|v x|≤B:=by
    by_cases X:x∈A
    · have cut:(e (q x)).1<b:=lt_of_not_ge (fun Z=>Xx ⟨X.1,Z⟩)
      have P:=pad x X.1 ⟨X.2,cut.le⟩
      change |χ x*u x|≤B
      rw [abs_mul,abs_of_nonneg (unit x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit x).2).trans P
    · change |χ x*u x|≤B
      simp only [off x X,zero_mul,abs_zero,B0]
  refine ⟨v,χ.contMDiff.mul us,fun x X Y=>read x ⟨X,Y⟩,?_,?_⟩
  · intro x X
    exact low x (fun D₀=>X.elim (fun w=>w D₀.1) (fun w=>w.not_ge D₀.2))
  · intro x
    by_cases H:x∈D
    · exact Or.inr (read x H)
    · exact Or.inl (low x H)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_two_literal_original_depths_give_one_smooth_padded_outer_test_height_on_the_same_actual_filling
