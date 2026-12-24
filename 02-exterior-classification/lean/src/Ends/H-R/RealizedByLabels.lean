import C30RSeatEndsFiniteInner
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Every open neighbourhood of a selected genuine finite label contains
points of the original section; one point works in both neighbourhoods. -/
private theorem commonRoom {H:ClassificationInput (M:=M) (S:=S)}
    {G:Set H.outside} (l:edgeOf G) {W V:Set (ActualS1OriginalLabel H)}
    (wo:IsOpen W)(vo:IsOpen V)(lw:l.val∈W)(lv:l.val∈V):
    (projectionRoom G W ∩ projectionRoom G V).Nonempty := by
  obtain ⟨b,⟨bw,bv⟩,z,zg,zb⟩ := mem_closure_iff.mp l.property.1 _ (wo.inter vo) ⟨lw,lv⟩
  exact ⟨H.actualOrbitProjection z,⟨z,⟨zg,⟨b,bw,zb.symm⟩⟩,rfl⟩,⟨z,⟨zg,⟨b,bv,zb.symm⟩⟩,rfl⟩⟩

private theorem node_spec {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (l:edgeOf R.sectionSet)
    (K:Comp (OrbitSpace H.flow H.outside)) :
    ∃(q:OrbitSpace H.flow H.outside)(W:Set (ActualS1OriginalLabel H)),
      q∈K.valᶜ ∧ IsOpen W ∧ l.val∈W ∧ projectionRoom R.sectionSet W ⊆ connectedComponentIn K.valᶜ q := by
  obtain ⟨W,wo,lw,pc,out⟩ := window_avoids_compact R l K
  obtain ⟨q,qw,_⟩ := commonRoom l wo wo lw lw
  exact ⟨q,W,out qw,wo,lw,pc.subset_connectedComponentIn qw out⟩

/-- At any single actual boundary label choose small connected original
interior rooms escaping successive orbit compacts. Their components define
one and only one genuine inverse-system end. The statement does not assert
yet that different boundary components define distinct ends. -/
theorem each_finite_label_reads_exactly_one_orbit_end
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H) (l:edgeOf R.sectionSet):
    ∃! e:TopologicalEnd (OrbitSpace H.flow H.outside),∀K,l.val∈limitsOver R.sectionSet (e.side K) := by
  classical
  let Q := OrbitSpace H.flow H.outside
  choose p W pk wo lw sub using node_spec R l
  let C := fun K:Comp Q => connectedComponentIn K.valᶜ (p K)
  have directed (K L:Comp Q)(inc:K.val⊆L.val):C L ⊆ C K := by
    obtain ⟨q,qk,ql⟩ := commonRoom l (wo K) (wo L) (lw K) (lw L)
    have a : q∈C K := sub K qk
    have b : q∈C L := sub L ql
    have outL : C L ⊆ K.valᶜ := fun y h ky => (show y∈L.valᶜ from connectedComponentIn_subset _ _ h) (inc ky)
    have toQ : C L ⊆ connectedComponentIn K.valᶜ q := isPreconnected_connectedComponentIn.subset_connectedComponentIn b outL
    have fromK : C K ⊆ connectedComponentIn K.valᶜ q :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn a (connectedComponentIn_subset _ _)
    exact toQ.trans (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (fromK (mem_connectedComponentIn (pk K))) (connectedComponentIn_subset _ _))
  let e:TopologicalEnd Q := ⟨C,fun K=>⟨p K,pk K,rfl⟩,directed⟩
  have read (K:Comp Q) : l.val∈limitsOver R.sectionSet (e.side K) := by
    apply _root_.mem_closure_iff.mpr
    intro A openA inA
    obtain ⟨z,⟨zA,zW⟩,u,ug,uz⟩ := mem_closure_iff.mp l.property.1 (A∩W K) (openA.inter (wo K)) ⟨inA,lw K⟩
    have inside : H.actualOrbitProjection u ∈ projectionRoom R.sectionSet (W K) :=
      ⟨u,⟨ug,⟨z,zW,uz.symm⟩⟩,rfl⟩
    exact ⟨z,zA,⟨u,⟨ug,sub K inside⟩,uz⟩⟩
  exact ⟨e,read,fun f hf=>end_unique_at_label R l f e hf read⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_finite_label_reads_exactly_one_orbit_end
