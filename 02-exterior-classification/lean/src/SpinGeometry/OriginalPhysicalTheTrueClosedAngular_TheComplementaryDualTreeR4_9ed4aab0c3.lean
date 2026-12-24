import C30RSeatSpin.OriginalPhysicalAFiniteNativeWireTreeHasItsOwnSeparatingCutsAndArbitrarySignedEdgeDifferences

/-! The primal tree differences can absorb every charge on its own
edges without changing any true face charge. The remaining edges thus
have the full dual reach, and exactness at the same middle cochains
forces those remaining edges to be a dual tree. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {E V F C : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] [Field C]

private theorem native_original_dual_column_at_one_wire
    (a b : E→F) (e : E) :
    nativeFiniteAngularFaceCoboundary (K:=C) a b (nativeAngularScalarUnit e)=
      nativeAngularScalarUnit (b e)-nativeAngularScalarUnit (a e) := by
  classical
  change (∑ j : E,nativeAngularScalarUnit (K:=C) e j •
      (nativeAngularScalarUnit (b j)-nativeAngularScalarUnit (a j)))=_
  rw [Finset.sum_eq_single e]
  · simp [nativeAngularScalarUnit]
  · intro j _ ne
    rw [nativeAngularScalarUnit_of_ne ne,zero_smul]
  · simp

theorem every_actual_closed_finite_wire_incidence_with_middle_exactness_partitions_its_whole_edge_set_into_the_primal_tree_and_its_dual_tree
    (a b : E→V) (c d : E→F)
    (primal : ∀ x y,Relation.EqvGen (nativeFiniteAngularWalkRelation a b) x y)
    (dual : ∀ x y,Relation.EqvGen (nativeFiniteAngularWalkRelation c d) x y)
    (exactMiddle : ∀ s : E→C,nativeFiniteAngularFaceCoboundary c d s=0↔
      ∃ h : V→C,nativeFiniteAngularVertexCoboundary a b h=s) :
    ∃ P Q : Finset E,Disjoint P Q ∧ P∪Q=Finset.univ ∧
      (∀ x y,originalSelectedNativeWalk a b P x y) ∧
      (∀ x y,originalSelectedNativeWalk c d Q x y) ∧
      (∀ e∈P,¬originalSelectedNativeWalk a b (P.erase e) (a e) (b e)) ∧
      (∀ e∈Q,¬originalSelectedNativeWalk c d (Q.erase e) (c e) (d e)) := by
  classical
  obtain ⟨P,pConn,pBr,prices⟩ :=
    a_finite_connected_native_wire_table_has_a_spanning_tree_whose_each_edge_value_is_an_independent_vertex_difference
      (C:=C) a b primal
  let Q := Finset.univ \ P
  let A := nativeFiniteAngularVertexCoboundary (K:=C) a b
  let B := nativeFiniteAngularFaceCoboundary (K:=C) c d
  have cBasis := native_original_dual_column_at_one_wire (C:=C) c d
  have compl (e : E) : e∈Q↔e∉P := by simp [Q]
  have moveCharge (s : E→C) : ∃ r : E→C,(∀ e∈P,r e=0) ∧ B r=B s := by
    obtain ⟨h,hi⟩ := prices (fun e=>s e.val)
    have kill : B (A h)=0 := (exactMiddle (A h)).2 ⟨h,rfl⟩
    refine ⟨s-A h,?_ ,?_⟩
    · intro e he
      change s e-(h (b e)-h (a e))=0
      rw [hi ⟨e,he⟩]
      exact sub_self _
    · rw [map_sub,kill,sub_zero]
  have noKernel (s : E→C) (off : ∀ e∈P,s e=0) (zero : B s=0) : s=0 := by
    obtain ⟨h,hs⟩ := (exactMiddle s).1 zero
    have same (x y : V) : h x=h y := by
      induction pConn x y with
      | rel x y r =>
        obtain ⟨e,own,x0,y0⟩ := r
        have kill : h (b e)-h (a e)=0 := (congrFun hs e).trans (off e own)
        rw [←x0,←y0]
        exact (sub_eq_zero.mp kill).symm
      | refl x => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h k => exact h.trans k
    funext e
    rw [← hs]
    change h (b e)-h (a e)=0
    rw [same (a e) (b e),sub_self]
  have qConn (f : F) : ∀ g,originalSelectedNativeWalk c d Q f g := by
    let Reach : Set F := {j | originalSelectedNativeWalk c d Q f j}
    let L := Finset.univ.filter (fun j=>j∈Reach)
    let Phi : (F→C) →ₗ[C] C := {
      toFun w:=∑j∈L,w j
      map_add' _ _:=Finset.sum_add_distrib
      map_smul' r w := by change (∑j∈L,r*w j)=r*(∑j∈L,w j); rw [Finset.mul_sum] }
    have read (j : F) : Phi (nativeAngularScalarUnit j)=if j∈Reach then 1 else 0 := by
      change (∑i∈L,nativeAngularScalarUnit (K:=C) j i)=_
      by_cases jr : j∈Reach
      · rw [if_pos jr,Finset.sum_eq_single j]
        · simp [nativeAngularScalarUnit]
        · intro i _ h
          exact nativeAngularScalarUnit_of_ne h
        · intro h
          exact (h (by simp [L,jr])).elim
      · rw [if_neg jr]
        apply Finset.sum_eq_zero
        intro i hi
        exact nativeAngularScalarUnit_of_ne (fun e=>jr (e ▸ (Finset.mem_filter.mp hi).2))
    have qSide (e : E) (hQ : e∈Q) : c e∈Reach↔d e∈Reach := by
      have path : originalSelectedNativeWalk c d Q (c e) (d e) :=
        Relation.EqvGen.rel _ _ ⟨e,hQ,rfl,rfl⟩
      exact ⟨fun go=>Relation.EqvGen.trans _ _ _ go path,
        fun go=>Relation.EqvGen.trans _ _ _ go (Relation.EqvGen.symm _ _ path)⟩
    have zeroQ (r : E→C) (vanish : ∀ e∈P,r e=0) : Phi (B r)=0 := by
      change Phi (∑ e : E,r e • (nativeAngularScalarUnit (d e)-nativeAngularScalarUnit (c e)))=0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro e _
      by_cases p : e∈P
      · rw [vanish e p,zero_smul,map_zero]
      · rw [map_smul,map_sub,read,read,if_congr (qSide e ((compl e).2 p)) rfl rfl,sub_self,smul_zero]
    have allEdge (e : E) : c e∈Reach↔d e∈Reach := by
      obtain ⟨r,vanish,sameCharge⟩ := moveCharge (nativeAngularScalarUnit e)
      have fixed := zeroQ r vanish
      rw [sameCharge,cBasis,map_sub,read,read] at fixed
      have same := sub_eq_zero.mp fixed
      have sides : ∀ j k : F,(if j∈Reach then (1:C) else 0)=(if k∈Reach then 1 else 0)→
          (j∈Reach↔k∈Reach) := by
        intro j k h
        by_cases a : j∈Reach <;> by_cases b : k∈Reach <;> simp_all
      exact (sides (d e) (c e) same).symm
    have along (x y : F) (route : Relation.EqvGen (nativeFiniteAngularWalkRelation c d) x y) :
        x∈Reach↔y∈Reach := by
      induction route with
      | rel x y h =>
        obtain ⟨e,l,r⟩ := h
        rw [←l,←r]
        exact allEdge e
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h k => exact h.trans k
    intro g
    exact (along f g (dual f g)).1 (Relation.EqvGen.refl f)
  have qBr (e : E) (he : e∈Q) :
      ¬originalSelectedNativeWalk c d (Q.erase e) (c e) (d e) := by
    have supportPath (x y : F) (h : originalSelectedNativeWalk c d (Q.erase e) x y) :
        ∃ s : E→C,(∀ e∈P,s e=0) ∧ s e=0 ∧ B s=nativeAngularScalarUnit y-nativeAngularScalarUnit x := by
      induction h with
      | rel x y path =>
        obtain ⟨j,hj,rfl,rfl⟩ := path
        have data := Finset.mem_erase.mp hj
        refine ⟨nativeAngularScalarUnit j,?_ ,nativeAngularScalarUnit_of_ne data.1.symm,cBasis j⟩
        exact fun i hi=>nativeAngularScalarUnit_of_ne
          (fun eq=>((compl j).1 data.2) (eq ▸ hi))
      | refl x => exact ⟨0,fun _ _=>rfl,rfl,by rw [map_zero,sub_self]⟩
      | symm _ _ _ ih =>
        obtain ⟨s,s0,se,hs⟩ := ih
        refine ⟨-s,fun j jP=>by change -s j=0; rw [s0 j jP,neg_zero],
          by change -s e=0; rw [se,neg_zero],?_⟩
        rw [map_neg,hs,neg_sub]
      | trans _ _ _ _ _ ih jh =>
        obtain ⟨s,ss,se,sr⟩ := ih
        obtain ⟨t,ts,te,tr⟩ := jh
        refine ⟨s+t,fun j h=>by change s j+t j=0; rw [ss j h,ts j h,add_zero],
          by change s e+t e=0; rw [se,te,add_zero],?_⟩
        rw [map_add,sr,tr]
        abel
    intro path
    obtain ⟨s,off,se,hs⟩ := supportPath _ _ path
    let r : E→C := nativeAngularScalarUnit e-s
    have r0 (i : E) (hi : i∈P) : r i=0 := by
      change nativeAngularScalarUnit e i-s i=0
      have ne : i≠e := fun h=>((compl e).1 he) (h ▸ hi)
      rw [off i hi,nativeAngularScalarUnit_of_ne ne,sub_zero]
    have zero : B r=0 := by change B (nativeAngularScalarUnit e-s)=0; rw [map_sub,hs,cBasis,sub_self]
    have all := congrFun (noKernel r r0 zero) e
    change nativeAngularScalarUnit e e-s e=0 at all
    rw [se,sub_zero] at all
    exact (one_ne_zero : (1:C)≠0) (by simpa [nativeAngularScalarUnit] using all)
  refine ⟨P,Q,?_ ,?_ ,pConn,qConn,pBr,qBr⟩
  · exact Finset.disjoint_left.mpr (fun e ep eq=>((compl e).1 eq) ep)
  · apply Finset.eq_univ_of_forall
    intro e
    by_cases p : e∈P
    · exact Finset.mem_union.mpr (Or.inl p)
    · exact Finset.mem_union.mpr (Or.inr ((compl e).2 p))

#print axioms every_actual_closed_finite_wire_incidence_with_middle_exactness_partitions_its_whole_edge_set_into_the_primal_tree_and_its_dual_tree
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
