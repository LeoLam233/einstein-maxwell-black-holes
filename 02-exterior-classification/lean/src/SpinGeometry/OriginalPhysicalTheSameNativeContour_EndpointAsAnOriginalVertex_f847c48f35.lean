import C30RSeatSpin.OriginalPhysicalTheSameNativeAngularContourNetworkIsItsOwnFiniteEmbeddedGraphWithDisjointEdgeInteriors
import C30RSeatSpin.OriginalPhysicalEveryActualMarkedCutLineHasItsOwnFiniteVerticalEdgesWithTrueOriginalEndpointsR2

/-! Refine the same original contour graph at a prescribed finite set of
actual physical cut endpoints. Its original circles and transverse
intersections are left unchanged; only the vertex sets on the very same
native real parameter circles are augmented. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {X : Type*} [TopologicalSpace X]

theorem the_same_finite_original_contour_network_retains_every_additional_actual_cut_endpoint_as_a_vertex
    [T2Space X] {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r)
    (extra : Set X) (extraF : extra.Finite)
    (extraOn : extra⊆⋃ i : ↥P,(D i.val).actualContour (r i.val)) :
    ∃ G : ActualOriginalAngularEmbeddedContourGraph P D r,extra⊆G.vertex := by
  classical
  let I := ↥P
  let γ (i : I) := (D i.val).realCircle (r i.val)
  let C (i : I) := (D i.val).actualContour (r i.val)
  let pair (i j : I) := if i=j then (∅ : Set X) else C i∩C j
  let W := extra∪⋃ i:I,⋃j:I,pair i j
  have pf (i j : I) : (pair i j).Finite := by
    by_cases h : i=j
    · simp [pair,h]
    · have neq : i.val≠j.val := fun eq=>h (Subtype.ext eq)
      simpa only [pair,if_neg h,C] using H.2.1 i.val i.property j.val j.property neq
  have wf : W.Finite := extraF.union (Set.finite_iUnion (fun i=>Set.finite_iUnion (pf i)))
  have cross {i j : I} {x:X} (ne : i≠j) (h : x∈C i) (k : x∈C j) : x∈W :=
    Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by simpa only [pair,if_neg ne] using (show x∈C i∩C j from ⟨h,k⟩)⟩⟩)
  have ran (i : I) : 0<r i.val ∧ r i.val≤(D i.val).limit :=
    ⟨(D i.val).inner_pos.trans (H.1 i.val i.property).1,(H.1 i.val i.property).2.le⟩
  have scopes (i : I) :=
    the_actual_angular_circle_is_covered_by_its_finite_marked_vertices_and_finitely_many_true_embedded_open_edges
      (D i.val) (ran i).1 (ran i).2 W wf
  choose S G Sf Gf sub cov data using scopes
  let V := W∪⋃i:I,γ i '' S i
  have Vf : V.Finite := wf.union (Set.finite_iUnion (fun i=>(Sf i).image (γ i)))
  have mark (i : I) {t:ℝ} (ht : t∈S i) : γ i t∈V :=
    Or.inr (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)
  have Wc : W⊆⋃ i:I,C i := by
    intro x input
    rcases input with he|hx
    · exact extraOn he
    · obtain ⟨i,h⟩ := mem_iUnion.mp hx
      obtain ⟨j,k⟩ := mem_iUnion.mp h
      by_cases eq : i=j
      · have absurd : False := by simpa [pair,eq] using k
        exact absurd.elim
      · have h' : x∈C i∩C j := by simpa only [pair,if_neg eq] using k
        exact mem_iUnion.mpr ⟨i,h'.1⟩
  have Vc : V⊆⋃ i:I,C i := by
    rintro x (w|m)
    · exact Wc w
    · obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp m
      exact mem_iUnion.mpr ⟨i,t,sub i ht,rfl⟩
  have edgeIn (i : I) (p : ℝ×ℝ) (hp : p∈G i) : (γ i '' Icc p.1 p.2)⊆C i := by
    rintro _ ⟨u,hu,rfl⟩
    have R := data i p hp
    exact ⟨u,⟨(sub i R.1).1.trans hu.1,hu.2.trans (sub i R.2.1).2⟩,rfl⟩
  have interiorIn (i : I) (p : ℝ×ℝ) (hp : p∈G i) :
      γ i '' Ioo p.1 p.2⊆C i :=
    (image_mono Ioo_subset_Icc_self).trans (edgeIn i p hp)
  refine ⟨⟨V,Vf,G,Gf,Vc,edgeIn,?_,?_,?_,?_,?_⟩,fun _ h=>Or.inl (Or.inl h)⟩
  · intro i p hp
    exact ⟨(data i p hp).2.2.1,mark i (data i p hp).1,mark i (data i p hp).2.1⟩
  · intro i p hp
    exact (data i p hp).2.2.2.2
  · intro i p hp
    apply Set.disjoint_left.mpr
    intro x hx hv
    have M := Set.disjoint_left.mp (data i p hp).2.2.2.1 hx
    rcases hv with hW|hS
    · exact M (Or.inl hW)
    · obtain ⟨j,t,ht,eq⟩ := mem_iUnion.mp hS
      by_cases ne : i=j
      · subst j
        exact M (Or.inr ⟨t,ht,eq⟩)
      · have jC : x∈C j := ⟨t,sub j ht,eq⟩
        exact M (Or.inl (cross ne (interiorIn i p hp hx) jC))
  · intro i j p q hp hq neq
    apply Set.disjoint_left.mpr
    intro x hx hy
    by_cases eq : i=j
    · subst j
      have pq : p≠q := neq.resolve_left (not_not.mpr rfl)
      obtain ⟨s,hs,se⟩ := hx
      obtain ⟨t,ht,te⟩ := hy
      have ps := data i p hp
      have qs := data i q hq
      have st : s=t := (D i.val).the_actual_contour_circle_does_not_repeat_inside_a_single_real_turn (ran i).1 (ran i).2
        (by linarith [(sub i ps.1).1,hs.1,ht.2,(sub i qs.2.1).2])
        (by linarith [hs.2,(sub i ps.2.1).2,ht.1,(sub i qs.1).1]) (se.trans te.symm)
      subst t
      have dis (p : ℝ×ℝ) (hp : p∈G i) : Disjoint (Ioo p.1 p.2) (S i) := by
        apply Set.disjoint_left.mpr
        intro z h1 h2
        exact Set.disjoint_left.mp (data i p hp).2.2.2.1 ⟨z,h1,rfl⟩ (Or.inr ⟨z,h2,rfl⟩)
      exact pq (two_true_marked_consecutive_gaps_with_an_interior_overlap_are_the_same (S i)
        ⟨ps.1,ps.2.1,ps.2.2.1,dis p hp⟩ ⟨qs.1,qs.2.1,qs.2.2.1,dis q hq⟩ hs ht)
    · exact Set.disjoint_left.mp (data i p hp).2.2.2.1 hx
        (Or.inl (cross eq (interiorIn i p hp hx) (interiorIn j q hq hy)))
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have h : x∈(γ i '' S i)∪⋃ p∈G i,γ i '' Ioo p.1 p.2 := by rwa [←cov i]
    rcases h with v|g
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,v⟩))
    · obtain ⟨p,pH⟩ := mem_iUnion.mp g
      obtain ⟨hP,xP⟩ := mem_iUnion.mp pH
      exact Or.inr ⟨i,p,hP,xP⟩

#print axioms the_same_finite_original_contour_network_retains_every_additional_actual_cut_endpoint_as_a_vertex
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
