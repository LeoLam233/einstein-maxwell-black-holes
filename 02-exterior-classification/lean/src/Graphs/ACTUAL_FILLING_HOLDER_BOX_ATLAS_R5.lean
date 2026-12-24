import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_GLOBAL_NATIVE_SPACE_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_PARTITION_R3

/-! A genuine compact filling produces its own finite collection
of closed written balls, strictly buffered inside the original
charts, whose interiors still cover the physical manifold. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology
noncomputable section
variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

theorem actualFilling_physical_atlas_has_finite_true_Holder_boxes
    (A : ActualSpatialMetricAtlas B) :
    ∃ N : Finset B,∃ H : ActualFillingHolderAtlas B N,
      (∀ k,H.chart k=A.chart k.val) ∧
      (∀ k,∃ r>0,H.core k=closedBall (A.chart k.val k.val) r) := by
  classical
  have P (x : B) : ∃ r>0,closedBall (A.chart x x) r⊆(A.chart x).target :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((A.chart x).open_target.mem_nhds ((A.chart x).map_source (A.memSource x)))
  choose r r₀ rS using P
  let O := fun x=>(A.chart x).source∩(A.chart x) ⁻¹' ball (A.chart x x) (r x)
  have Oo (x : B) : IsOpen (O x) :=
    (A.chart x).continuousOn.isOpen_inter_preimage (A.chart x).open_source isOpen_ball
  have V (x : B) : x∈O x := ⟨A.memSource x,mem_ball_self (r₀ x)⟩
  obtain ⟨N,H⟩ := isCompact_univ.elim_finite_subcover O Oo (fun x _=>mem_iUnion.mpr ⟨x,V x⟩)
  let F : ActualFillingHolderAtlas B N :=
    { chart:=fun k=>A.chart k.val
      core:=fun k=>closedBall (A.chart k.val k.val) (r k.val)
      core_in_target:=fun k=>rS k.val
      cover:=fun x=>by
        obtain ⟨y,Y⟩ := mem_iUnion.mp (H (mem_univ x))
        obtain ⟨hy,hyx⟩ := mem_iUnion.mp Y
        refine ⟨⟨y,hy⟩,hyx.1,?_⟩
        exact (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) hyx.2 }
  exact ⟨N,F,fun _=>rfl,fun k=>⟨r k.val,r₀ k.val,rfl⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_atlas_has_finite_true_Holder_boxes
