import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import C30RSeatSpin.OriginalPhysicalTheSameClosedAngularTreeCotreeMakesEveryTrueTriangleGroupTransportAnActualVertexGaugeR2
import C30RSeatSpin.OriginalPhysicalCompatibleTrueLocalPathSpokesAcrossAnActualOpenCoverEliminateEveryNativeLoopR2
import C30RSeatSpin.OriginalPhysicalEachActualOpenAngularStarContractsToItsOwnVertexAndKeepsOnePhysicalSpokeInEveryCommonCell

/-! The genuine finite angles provide the local path spokes. Filling the
triangle relations in the fundamental group itself, instead of in its
mod-two abelianization, lets the actual primal and dual trees normalize
all these spokes simultaneously. The resulting local gauges concern paths
on the original angular carrier, so they test every native loop. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X K : Type u} [TopologicalSpace X]

namespace ActualOriginalAngularFiniteSimplicialRealization
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

private theorem actual_recorded_pair_is_present_in_every_original_containing_simplex
    {S : Set K} (hs : S∈R.complex) (i j : R.ActiveVertex)
    (hi : i.val∈S) (hj : j.val∈S) : R.actualOriginalPrimalEdge i j :=
  R.everyFacePresent S hs _ (by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|hj'
    · exact hi
    · exact (mem_singleton_iff.mp hj').symm ▸ hj)

private theorem actual_recorded_edge_stays_inside_every_original_containing_simplex
    {S : Set K} (hs : S∈R.complex) (i j : R.ActiveVertex)
    (e : R.actualOriginalPrimalEdge i j) (hi : i.val∈S) (hj : j.val∈S) :
    range (R.nativeRecordedAngularEdgePath i j e)⊆R.nativeBarycentricCell S := by
  rw [R.nativeRecordedAngularEdgePath_is_the_same_physical_path_in_each_original_containing_cell i j e hs hi hj]
  exact R.nativeRecordedSimplexStraightPath_has_range_inside_the_same_physical_cell hs _ _

private theorem actual_recorded_spoke_stays_inside_every_original_containing_simplex
    {S : Set K} (hs : S∈R.complex) (i : R.ActiveVertex) {x : X}
    (u : x∈R.actualOpenStar i.val) (xs : x∈R.nativeBarycentricCell S) :
    range (R.nativePositiveStarSpoke i u)⊆R.nativeBarycentricCell S := by
  rw [R.nativePositiveStarSpoke_is_the_same_physical_segment_in_each_original_containing_cell i u hs xs]
  exact R.nativeRecordedSimplexStraightPath_has_range_inside_the_same_physical_cell hs _ _

end ActualOriginalAngularFiniteSimplicialRealization

namespace ActualNativeAngularTreeCotree
open Path.Homotopic.Quotient

theorem the_actual_primal_and_dual_trees_on_one_closed_native_angle_kill_all_its_actual_path_loops
    [PathConnectedSpace X] {R : ActualOriginalAngularFiniteSimplicialRealization K X}
    (D : ActualNativeAngularTreeCotree R) : SimplyConnectedSpace X := by
  classical
  let V := R.ActiveVertex
  let c (i : V) := R.actualPhysicallyNamedVertex i.val i.property
  let o : X := Classical.choice inferInstance
  let anchor (i : V) : Path o (c i) := PathConnectedSpace.somePath o (c i)
  let p (i : V) := Path.Homotopic.Quotient.mk (anchor i)
  let G := (FundamentalGroup X o)ᵐᵒᵖ
  let based (i j : V) (a : Path.Homotopic.Quotient (c i) (c j)) : G :=
    MulOpposite.op (FundamentalGroup.fromPath (((p i).trans a).trans (p j).symm))
  have based_refl (i : V) : based i i (Path.Homotopic.Quotient.refl (c i))=1 := by
    apply MulOpposite.unop_injective
    change ((p i).trans (Path.Homotopic.Quotient.refl (c i))).trans (p i).symm=
      Path.Homotopic.Quotient.refl o
    rw [trans_refl,trans_symm]
  have based_concat (i j k : V) (a : Path.Homotopic.Quotient (c i) (c j))
      (b : Path.Homotopic.Quotient (c j) (c k)) :
      based i j a*based j k b=based i k (a.trans b) := by
    apply MulOpposite.unop_injective
    change (((p i).trans a).trans (p j).symm).trans (((p j).trans b).trans (p k).symm)=
      ((p i).trans (a.trans b)).trans (p k).symm
    simp only [trans_assoc]
    rw [←trans_assoc (p j).symm (p j),symm_trans,refl_trans]
  let g (i j : V) : G := if e : R.actualOriginalPrimalEdge i j then
    based i j (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e)) else 1
  have g_read (i j : V) (e : R.actualOriginalPrimalEdge i j) :
      g i j=based i j (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e)) := dite_eq_left e
  have reverse (i j : V) (e : R.actualOriginalPrimalEdge i j) : R.actualOriginalPrimalEdge j i := by
    change ({j.val,i.val}:Set K)∈R.complex
    rw [Set.pair_comm]
    exact e
  have dia (i : V) : g i i=1 := by
    have h : i.val∈({i.val}:Set K) := mem_singleton _
    have e := R.actual_recorded_pair_is_present_in_every_original_containing_simplex i.property i i h h
    have s := R.actual_recorded_edge_stays_inside_every_original_containing_simplex i.property i i e h h
    have atc := R.nativeVertex_is_in_each_own_recorded_barycentric_cell i h
    have const : range (Path.refl (c i))⊆R.nativeBarycentricCell {i.val} := by
      rintro _ ⟨t,rfl⟩
      exact atc
    have E : Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i i e)=Path.Homotopic.Quotient.refl (c i) :=
      Path.Homotopic.Quotient.eq.mpr (R.nativePathsInTheSameBarycentricCell_are_homotopic i.property s const)
    rw [g_read i i e,E,based_refl]
  have rev (i j : V) : g j i=(g i j)⁻¹ := by
    by_cases e : R.actualOriginalPrimalEdge i j
    · let f := reverse i j e
      have hi : i.val∈({i.val,j.val}:Set K) := Or.inl rfl
      have hj : j.val∈({i.val,j.val}:Set K) := Or.inr (mem_singleton _)
      have a := R.actual_recorded_edge_stays_inside_every_original_containing_simplex e i j e hi hj
      have b := R.actual_recorded_edge_stays_inside_every_original_containing_simplex e j i f hj hi
      have both : range ((R.nativeRecordedAngularEdgePath i j e).trans (R.nativeRecordedAngularEdgePath j i f))⊆
          R.nativeBarycentricCell {i.val,j.val} := by rw [Path.trans_range]; exact union_subset a b
      have const : range (Path.refl (c i))⊆R.nativeBarycentricCell {i.val,j.val} := by
        rintro _ ⟨t,rfl⟩
        exact R.nativeVertex_is_in_each_own_recorded_barycentric_cell i hi
      have E : (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e)).trans (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath j i f))=
          Path.Homotopic.Quotient.refl (c i) := by
        rw [←mk_trans]
        exact Path.Homotopic.Quotient.eq.mpr (R.nativePathsInTheSameBarycentricCell_are_homotopic e both const)
      have product : g i j*g j i=1 := by rw [g_read i j e,g_read j i f,based_concat,E,based_refl]
      calc
        _=1*g j i := (one_mul _).symm
        _=((g i j)⁻¹*g i j)*g j i := by rw [inv_mul_cancel]
        _=(g i j)⁻¹*(g i j*g j i) := mul_assoc _ _ _
        _=_ := by rw [product,mul_one]
    · have f : ¬ R.actualOriginalPrimalEdge j i := fun h=>e (reverse j i h)
      simp [g,e,f]
  have tri (i j k : V) (h : ({i.val,j.val,k.val}:Set K)∈R.complex) : g i j*g j k=g i k := by
    have ii : i.val∈({i.val,j.val,k.val}:Set K) := Or.inl rfl
    have jj : j.val∈({i.val,j.val,k.val}:Set K) := Or.inr (Or.inl rfl)
    have kk : k.val∈({i.val,j.val,k.val}:Set K) := Or.inr (Or.inr (mem_singleton _))
    let u := R.actual_recorded_pair_is_present_in_every_original_containing_simplex h i j ii jj
    let v := R.actual_recorded_pair_is_present_in_every_original_containing_simplex h j k jj kk
    let w := R.actual_recorded_pair_is_present_in_every_original_containing_simplex h i k ii kk
    have a := R.actual_recorded_edge_stays_inside_every_original_containing_simplex h i j u ii jj
    have b := R.actual_recorded_edge_stays_inside_every_original_containing_simplex h j k v jj kk
    have d := R.actual_recorded_edge_stays_inside_every_original_containing_simplex h i k w ii kk
    have both : range ((R.nativeRecordedAngularEdgePath i j u).trans (R.nativeRecordedAngularEdgePath j k v))⊆
        R.nativeBarycentricCell {i.val,j.val,k.val} := by rw [Path.trans_range]; exact union_subset a b
    have E : (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j u)).trans (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath j k v))=
        Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i k w) := by
      rw [←mk_trans]
      exact Path.Homotopic.Quotient.eq.mpr (R.nativePathsInTheSameBarycentricCell_are_homotopic h both d)
    rw [g_read i j u,g_read j k v,g_read i k w,based_concat,E]
  obtain ⟨h,correct⟩ := D.every_true_triangle_transport_in_an_arbitrary_group_is_the_same_actual_vertex_difference g dia rev tri
  let loop (i : V) : Path.Homotopic.Quotient o o := (MulOpposite.unop (h i)).toPath
  let representative (i : V) : Path o o :=
    @Quotient.out (Path o o) (Path.Homotopic.setoid o o) (loop i)
  have class_of_representative (i : V) :
      Path.Homotopic.Quotient.mk (representative i)=loop i :=
    @Quotient.out_eq (Path o o) (Path.Homotopic.setoid o o) (loop i)
  let lead (i : V) : Path o (c i) := (representative i).trans (anchor i)
  have lead_is (i : V) : Path.Homotopic.Quotient.mk (lead i)=(loop i).trans (p i) := by
    unfold lead
    rw [mk_trans,class_of_representative]
  have edge_lead (i j : V) (e : R.actualOriginalPrimalEdge i j) :
      (Path.Homotopic.Quotient.mk (lead i)).trans (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e))=Path.Homotopic.Quotient.mk (lead j) := by
    have a := correct i j e
    rw [g_read i j e] at a
    have E := congrArg (fun z : G=>(MulOpposite.unop z).toPath) a
    let link := Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e)
    change ((p i).trans link).trans (p j).symm=(loop i).symm.trans (loop j) at E
    rw [lead_is i,lead_is j]
    change ((loop i).trans (p i)).trans link=(loop j).trans (p j)
    calc
      _=((loop i).trans (((p i).trans link).trans (p j).symm)).trans (p j) := by
        simp only [trans_assoc,symm_trans,trans_refl]
      _=((loop i).trans ((loop i).symm.trans (loop j))).trans (p j) :=
        congrArg (fun z : Path.Homotopic.Quotient o o=>((loop i).trans z).trans (p j)) E
      _=_ := by rw [←trans_assoc (loop i),trans_symm,refl_trans]
  let W (i : V) := R.actualOpenStar i.val
  have cover (x : X) : ∃ i,x∈W i := by
    obtain ⟨i,pos⟩ := R.every_actual_original_angular_point_belongs_to_a_true_positive_label_open_star x
    have marked := R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face x {i}
      (fun _ h=>(mem_singleton_iff.mp h).symm ▸ pos)
    exact ⟨⟨i,marked⟩,pos⟩
  have agree (i j : V) (x : X) (u : x∈W i) (v : x∈W j) :
      Path.Homotopic ((lead i).trans (R.nativePositiveStarSpoke i u))
        ((lead j).trans (R.nativePositiveStarSpoke j v)) := by
    let S := R.nativeActualSimplexAt x
    have iIn := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 u
    have jIn := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 v
    let e := R.actual_recorded_pair_is_present_in_every_original_containing_simplex S.property.1 i j iIn jIn
    have a := R.actual_recorded_edge_stays_inside_every_original_containing_simplex S.property.1 i j e iIn jIn
    have b := R.actual_recorded_spoke_stays_inside_every_original_containing_simplex S.property.1 j v S.property.2
    have d := R.actual_recorded_spoke_stays_inside_every_original_containing_simplex S.property.1 i u S.property.2
    have both : range ((R.nativeRecordedAngularEdgePath i j e).trans (R.nativePositiveStarSpoke j v))⊆
        R.nativeBarycentricCell S.val := by rw [Path.trans_range]; exact union_subset a b
    have E : (Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e)).trans (Path.Homotopic.Quotient.mk (R.nativePositiveStarSpoke j v))=
        Path.Homotopic.Quotient.mk (R.nativePositiveStarSpoke i u) := by
      rw [←mk_trans]
      exact Path.Homotopic.Quotient.eq.mpr (R.nativePathsInTheSameBarycentricCell_are_homotopic S.property.1 both d)
    apply Path.Homotopic.Quotient.eq.mp
    let u₀ := Path.Homotopic.Quotient.mk (R.nativePositiveStarSpoke i u)
    let v₀ := Path.Homotopic.Quotient.mk (R.nativePositiveStarSpoke j v)
    let e₀ := Path.Homotopic.Quotient.mk (R.nativeRecordedAngularEdgePath i j e)
    let a₀ := Path.Homotopic.Quotient.mk (lead i)
    let b₀ := Path.Homotopic.Quotient.mk (lead j)
    calc
      _=a₀.trans u₀ := mk_trans _ _
      _=a₀.trans (e₀.trans v₀) :=
        congrArg (fun q : Path.Homotopic.Quotient (c i) x=>a₀.trans q) E.symm
      _=(a₀.trans e₀).trans v₀ := (trans_assoc _ _ _).symm
      _=b₀.trans v₀ := congrArg (fun q : Path.Homotopic.Quotient o (c j)=>q.trans v₀) (edge_lead i j e)
      _=_ := (mk_trans _ _).symm
  exact a_true_open_cover_with_simply_connected_rooms_and_compatible_based_native_spokes_gives_actual_simple_connectedness
    W (fun i=>R.actual_open_star_is_open i.val) R.nativePositiveStar_simplyConnected cover
    o c lead (fun i _ h=>R.nativePositiveStarSpoke i h)
    (fun i _ h=>R.nativePositiveStarSpoke_stays_inside_its_same_actual_positive_star i h) agree

#print axioms the_actual_primal_and_dual_trees_on_one_closed_native_angle_kill_all_its_actual_path_loops
end ActualNativeAngularTreeCotree
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
