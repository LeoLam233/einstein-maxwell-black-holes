import C30RSeatSpin.OriginalPhysicalTheSameNativeClosedAngularTriangulationKeepsTheActualEdgesAndTrianglesInItsDisjointPrimalAndDualTreesR2
import C30RSeatSpin.OriginalPhysicalEveryNativePrimalTreeNormalizesItsEntireEdgeTransportInAnArbitraryGroupWithoutCommutativity
import C30RSeatSpin.OriginalPhysicalEveryNonemptyNativeDualSubforestHasOneActualFaceWithExactlyOneRetainedWireR2

/-! Once edge transport is normalized on the actual primal tree, its
remaining nonidentity edges would form a nonempty native dual forest.
Its leaf face has exactly one nonidentity edge, contrary to the true
three-edge relation on the same physical triangle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
noncomputable section
set_option autoImplicit false

variable {X K G : Type*} [TopologicalSpace X] [Group G]

private theorem actual_tree_cotree_keeps_the_two_possible_orders_of_each_true_wire
    {R : ActualOriginalAngularFiniteSimplicialRealization K X} (D : ActualNativeAngularTreeCotree R)
    (e : R.RealUnorientedEdge) (u v : R.ActiveVertex) (pair : e.val={u.val,v.val}) :
    (D.vertexStart e=u∧D.vertexFinish e=v)∨(D.vertexStart e=v∧D.vertexFinish e=u) := by
  have read := (D.vertexExact e).symm.trans pair
  have a : (D.vertexStart e).val∈({u.val,v.val}:Set K) := read ▸ (Or.inl rfl :
    (D.vertexStart e).val∈({(D.vertexStart e).val,(D.vertexFinish e).val}:Set K))
  have b : (D.vertexFinish e).val∈({u.val,v.val}:Set K) := read ▸ (Or.inr (mem_singleton _) :
    (D.vertexFinish e).val∈({(D.vertexStart e).val,(D.vertexFinish e).val}:Set K))
  rw [mem_insert_iff,mem_singleton_iff] at a b
  rcases a with x|x <;> rcases b with y|y
  · exact (D.vertexDistinct e (Subtype.ext (x.trans y.symm))).elim
  · exact Or.inl ⟨Subtype.ext x,Subtype.ext y⟩
  · exact Or.inr ⟨Subtype.ext x,Subtype.ext y⟩
  · exact (D.vertexDistinct e (Subtype.ext (x.trans y.symm))).elim

theorem ActualNativeAngularTreeCotree.every_true_triangle_transport_in_an_arbitrary_group_is_the_same_actual_vertex_difference
    {R : ActualOriginalAngularFiniteSimplicialRealization K X} (D : ActualNativeAngularTreeCotree R)
    (g : R.ActiveVertex→R.ActiveVertex→G)
    (diag : ∀ i,g i i=1) (rev : ∀ i j,g j i=(g i j)⁻¹)
    (tri : ∀ i j k,({i.val,j.val,k.val}:Set K)∈R.complex→g i j*g j k=g i k) :
    ∃ v : R.ActiveVertex→G,∀ i j,R.actualOriginalPrimalEdge i j→g i j=(v i)⁻¹*v j := by
  classical
  let E := R.RealUnorientedEdge
  letI : DecidableEq E := Classical.decEq E
  let F := R.NativeClosedTriangle
  let V := R.ActiveVertex
  let a := D.vertexStart
  let b := D.vertexFinish
  let c := D.faceFirst
  let d := D.faceSecond
  letI : Finite F := R.finiteComplex.subset (fun _ h=>h.1)
  letI : Fintype F := Fintype.ofFinite F
  obtain ⟨h,hPrimal⟩ :=
    every_separating_native_wire_forest_allows_arbitrary_group_transport_as_true_vertex_differences
      a b (fun e=>g (a e) (b e)) D.primal D.eachPrimalCut
  let q (i j : V) := h i*g i j*(h j)⁻¹
  have qDiag (i : V) : q i i=1 := by dsimp [q]; rw [diag]; group
  have qRev (i j : V) : q j i=(q i j)⁻¹ := by
    dsimp [q]
    rw [rev i j]
    group
  have qTri (i j k : V) (own : ({i.val,j.val,k.val}:Set K)∈R.complex) :
      q i j*q j k=q i k := by
    change (h i*g i j*(h j)⁻¹)*(h j*g j k*(h k)⁻¹)=h i*g i k*(h k)⁻¹
    calc
      _=h i*(g i j*g j k)*(h k)⁻¹ := by group
      _=_ := by rw [tri i j k own]
  have pUnit (e : E) (own : e∈D.primal) : q (a e) (b e)=1 := by
    dsimp [q]
    rw [←hPrimal e own]
    group
  let U := D.dual.filter (fun e : E=>q (a e) (b e)≠1)
  have support (e : E) (no : q (a e) (b e)≠1) : e∈U :=
    Finset.mem_filter.mpr ⟨(D.allRealEdges e).resolve_left (fun ep=>no (pUnit e ep)),no⟩
  have localOne (e : E) (u v : V) (pair : e.val={u.val,v.val}) (quiet : e∉U) : q u v=1 := by
    have base : q (a e) (b e)=1 := by by_contra no; exact quiet (support e no)
    rcases actual_tree_cotree_keeps_the_two_possible_orders_of_each_true_wire D e u v pair with ext|ext
    · exact ext.1 ▸ ext.2 ▸ base
    · have reversed : q (b e) (a e)=1 := by rw [qRev,base,inv_one]
      exact ext.1 ▸ ext.2 ▸ reversed
  have empty : ¬ U.Nonempty := by
    intro nonempty
    have cut (e : E) (inU : e∈U) : ¬originalSelectedNativeWalk c d (U.erase e) (c e) (d e) := by
      intro path
      have incl : U.erase e⊆D.dual.erase e := by
        intro j hj
        obtain ⟨ne,own⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp own).1⟩
      exact D.eachDualCut e (Finset.mem_filter.mp inU).1 (original_selected_walk_is_monotone_in_its_actual_finite_wire_set c d incl path)
    obtain ⟨f,e,inU,trueF,only⟩ :=
      every_nonempty_native_wire_forest_has_an_actual_incident_vertex_touched_by_exactly_one_of_its_own_wires
        c d U nonempty (fun e _=>D.faceDistinct e) cut
    have eF : e.val⊆f.val := (D.faceExact e f).2 (trueF.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))
    obtain ⟨i,j,k,ij,ik,jk,shape⟩ := f.property.2
    have mark (x : K) (hx : x∈f.val) : ({x}:Set K)∈R.complex :=
      R.everyFacePresent f.val f.property.1 _ (singleton_subset_iff.mpr hx)
    let u : V := ⟨i,mark i (shape.symm ▸ Or.inl rfl)⟩
    let v : V := ⟨j,mark j (shape.symm ▸ Or.inr (Or.inl rfl))⟩
    let w : V := ⟨k,mark k (shape.symm ▸ Or.inr (Or.inr (mem_singleton k)))⟩
    have uvIn : ({u.val,v.val}:Set K)⊆f.val := by rw [shape]; change ({i,j}:Set K)⊆{i,j,k}; intro z hz; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto
    have vwIn : ({v.val,w.val}:Set K)⊆f.val := by rw [shape]; change ({j,k}:Set K)⊆{i,j,k}; intro z hz; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto
    have uwIn : ({u.val,w.val}:Set K)⊆f.val := by rw [shape]; change ({i,k}:Set K)⊆{i,j,k}; intro z hz; simp only [mem_insert_iff,mem_singleton_iff] at *; tauto
    let uv : E := ⟨{i,j},R.everyFacePresent f.val f.property.1 _ uvIn,i,j,ij,rfl⟩
    let vw : E := ⟨{j,k},R.everyFacePresent f.val f.property.1 _ vwIn,j,k,jk,rfl⟩
    let uw : E := ⟨{i,k},R.everyFacePresent f.val f.property.1 _ uwIn,i,k,ik,rfl⟩
    have neUVVW : uv≠vw := by
      intro eq
      have sets : ({i,j}:Set K)={j,k} := congrArg Subtype.val eq
      have hit := sets ▸ (show i∈({i,j}:Set K) from Or.inl rfl)
      exact hit.elim ij (fun h=>ik (mem_singleton_iff.mp h))
    have neUVUW : uv≠uw := by
      intro eq
      have sets : ({i,j}:Set K)={i,k} := congrArg Subtype.val eq
      have hit := sets ▸ (show j∈({i,j}:Set K) from Or.inr (mem_singleton j))
      exact hit.elim ij.symm (fun h=>jk (mem_singleton_iff.mp h))
    have neVWUW : vw≠uw := by
      intro eq
      have sets : ({j,k}:Set K)={i,k} := congrArg Subtype.val eq
      have hit := sets ▸ (show j∈({j,k}:Set K) from Or.inl rfl)
      exact hit.elim ij.symm (fun h=>jk (mem_singleton_iff.mp h))
    have require (a0 b0 : V) (e0 : E) (pair : e0.val={a0.val,b0.val})
        (atF : e0.val⊆f.val) (no : q a0 b0≠1) : e0=e := by
      have sides := (D.faceExact e0 f).1 atF
      exact only e0 (by by_contra not; exact no (localOne e0 a0 b0 pair not))
        (sides.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))
    have triangle : q u v*q v w=q u w :=
      qTri u v w (shape ▸ f.property.1)
    have first : q u v=1 := by
      by_contra bad
      have same := require u v uv rfl uvIn bad
      have second : q v w=1 := by
        by_contra wrong
        exact neUVVW (same.trans (require v w vw rfl vwIn wrong).symm)
      have third : q u w=1 := by
        by_contra wrong
        exact neUVUW (same.trans (require u w uw rfl uwIn wrong).symm)
      rw [second,third,mul_one] at triangle
      exact bad triangle
    have second : q v w=1 := by
      by_contra bad
      have same := require v w vw rfl vwIn bad
      have third : q u w=1 := by
        by_contra wrong
        exact neVWUW (same.trans (require u w uw rfl uwIn wrong).symm)
      rw [first,third,one_mul] at triangle
      exact bad triangle
    have third : q u w=1 := by rw [first,second,one_mul] at triangle; exact triangle.symm
    have read (x : V) (hm : x.val∈f.val) : x=u∨x=v∨x=w := by
      rw [shape] at hm
      change x.val=i∨x.val=j∨x.val=k at hm
      exact hm.elim (fun q=>Or.inl (Subtype.ext q))
        (fun q=>q.elim (fun q=>Or.inr (Or.inl (Subtype.ext q))) (fun q=>Or.inr (Or.inr (Subtype.ext q))))
    have t1 : (a e).val∈f.val := eF ((D.vertexExact e).symm ▸
      (show (a e).val∈({(a e).val,(b e).val}:Set K) from Or.inl rfl))
    have t2 : (b e).val∈f.val := eF ((D.vertexExact e).symm ▸
      (show (b e).val∈({(a e).val,(b e).val}:Set K) from Or.inr (mem_singleton _)))
    have impossible : q (a e) (b e)=1 := by
      rcases read (a e) t1 with a0|a0|a0 <;> rcases read (b e) t2 with b0|b0|b0 <;> rw [a0,b0]
      · exact qDiag _
      · exact first
      · exact third
      · rw [qRev u v,first,inv_one]
      · exact qDiag _
      · exact second
      · rw [qRev u w,third,inv_one]
      · rw [qRev v w,second,inv_one]
      · exact qDiag _
    exact (Finset.mem_filter.mp inU).2 impossible
  refine ⟨h,?_⟩
  intro i j edge
  by_cases same : i=j
  · subst j
    rw [diag,inv_mul_cancel]
  let e : E := ⟨{i.val,j.val},edge,i.val,j.val,(fun eq=>same (Subtype.ext eq)),rfl⟩
  have quiet : e∉U := fun h=>empty ⟨e,h⟩
  have one := localOne e i j rfl quiet
  calc
    _=(h i)⁻¹*q i j*h j := by dsimp [q]; group
    _=_ := by rw [one,mul_one]

#print axioms ActualNativeAngularTreeCotree.every_true_triangle_transport_in_an_arbitrary_group_is_the_same_actual_vertex_difference
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
