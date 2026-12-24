import TOD4_S1_ACTUAL_DISTINGUISHED_CUT_PHYSICAL_OPEN_SIDES_R7
import TOD4_S1_ACTUAL_ORIGINAL_CAUSAL_ARC_CANNOT_STAY_IN_STRICT_GRAPH_GERM_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Any original graph that reads on the old cut inside the DOC
has its true strict conormal at each such interior point. The
one ambient chart and the derivative are those of the original
embedding, not a later stationary height or a new cone. -/
theorem ClassificationInput.actualS1_old_cut_gives_strict_conormal_to_its_actual_interior_graph
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside)
    (G : Set M) (inside : G ∩ H.outside ⊆ range H.cut.inclusion)
    (x : H.cutComponent a) :
    ActualS1StrictConormalGerm H G x.val.val := by
  obtain ⟨I,U,_Uo,X,MU,_Z⟩ := H.actualS1_distinguished_cut_has_cooriented_physical_room a x
  refine ⟨I.a,I.U∩H.outside, Prod.fst∘I.e.symm,
    I.o.inter H.actualOutside_isOpen,⟨MU x.val X,x.val.property⟩, (fun y Y=>I.dom Y.1),?_⟩
  intro y Y GY
  have S := inside (show y∈G∩H.outside from ⟨GY,Y.2⟩)
  have J := I.jet y Y.1 S
  exact ⟨(I.eq0 y Y.1).mp S, J.1.differentiableAt (by simp), fun v V=>(J.2.1 v V).ne'⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_old_cut_gives_strict_conormal_to_its_actual_interior_graph
