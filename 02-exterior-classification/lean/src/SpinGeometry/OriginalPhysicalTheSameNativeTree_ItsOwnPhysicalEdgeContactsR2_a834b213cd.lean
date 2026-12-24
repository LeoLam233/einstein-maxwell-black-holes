import C30RSeatSpin.OriginalPhysicalTheSameNativeClosedAngularTriangulationKeepsTheActualEdgesAndTrianglesInItsDisjointPrimalAndDualTreesR2
import C30RSeatSpin.OriginalPhysicalEveryTrueAngularVertexHasItsOwnConnectedLinkAndExactRadialProductOnThePuncturedStarR3

/-! The primal and dual neighborhoods are cut on the original geometric
complex by the same three-quarter level. A triangle can meet another
on the low side only in a dual edge; two genuine vertex blocks on the
high side meet only across a primal edge. No second triangulation is
selected or required. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology Metric
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}

namespace ActualNativeAngularTreeCotree

variable (D : ActualNativeAngularTreeCotree R)

def nativeCutWeight (x : X) (i : K) : ℝ := (R.sameCarrier x).val i

def nativeCutWireWeight (x : X) (e : R.RealUnorientedEdge) : ℝ :=
  nativeCutWeight (R:=R) x (D.vertexStart e).val + nativeCutWeight (R:=R) x (D.vertexFinish e).val

def nativeTreeCutHigh : Set X := by
  classical
  exact {x | (∃ i : K,(3:ℝ)/4≤nativeCutWeight (R:=R) x i) ∨
    ∃ e : R.RealUnorientedEdge,e∈D.primal ∧ (3:ℝ)/4≤D.nativeCutWireWeight x e}

def nativeTreeCutLow : Set X := by
  classical
  exact {x | (∀ i : K,nativeCutWeight (R:=R) x i≤(3:ℝ)/4) ∧
    ∀ e : R.RealUnorientedEdge,e∈D.primal→D.nativeCutWireWeight x e≤(3:ℝ)/4}

def nativeTreeCutHighVertexRoom (a : R.ActiveVertex) : Set X :=
  {x∈D.nativeTreeCutHigh | ∀ i : K,nativeCutWeight (R:=R) x i≤nativeCutWeight (R:=R) x a.val}

def nativeTreeCutLowFaceRoom (t : R.NativeClosedTriangle) : Set X :=
  R.nativeBarycentricCell t.val ∩ D.nativeTreeCutLow

omit D in
theorem nativeCutWeight_data {S : Set K} {x : X} (hx : x∈R.nativeBarycentricCell S) :
    letI : Finite K := R.labelsFinite
    letI : Fintype K := Fintype.ofFinite K
    (∀ i,0≤nativeCutWeight (R:=R) x i) ∧
    (∑ i,nativeCutWeight (R:=R) x i)=1 ∧
    ∀ i∉S,nativeCutWeight (R:=R) x i=0 := by
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  exact (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support S)
    (R.sameCarrier x).val).1 hx

omit D in
private theorem native_weight_partial_sum_le_one (x : X) (s : Finset K) :
    (∑ i∈s,nativeCutWeight (R:=R) x i)≤1 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  have data := nativeCutWeight_data (R.nativeActualSimplexAt x).property.2
  rw [←data.2.1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>data.1 i)

private theorem actual_cut_pair_label_set_subset_is_equality {A : Type*} {a b c d : A}
    (ab : a≠b) (h : ({a,b}:Set A)⊆{c,d}) : ({a,b}:Set A)={c,d} := by
  have ha : a=c∨a=d := h (Or.inl rfl)
  have hb : b=c∨b=d := h (Or.inr rfl)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (ab rfl).elim
  · rfl
  · ext x
    simp only [mem_insert_iff,mem_singleton_iff,or_comm]
  · exact (ab rfl).elim

private theorem cut_finite_three_quarter_test_covers_the_same_actual_carrier :
    D.nativeTreeCutHigh∪D.nativeTreeCutLow=univ := by
  classical
  ext x
  constructor
  · intro _
    exact mem_univ x
  · intro _
    by_cases h : x∈D.nativeTreeCutHigh
    · exact Or.inl h
    · exact Or.inr ⟨fun i=>le_of_not_ge (fun hi=>h (Or.inl ⟨i,hi⟩)),
        fun e he=>le_of_not_ge (fun hw=>h (Or.inr ⟨e,he,hw⟩))⟩

theorem the_native_primal_and_dual_three_quarter_tests_cover_the_same_carrier :
    D.nativeTreeCutHigh∪D.nativeTreeCutLow=univ :=
  D.cut_finite_three_quarter_test_covers_the_same_actual_carrier

theorem the_true_high_cut_is_the_union_of_its_closed_actual_maximal_weight_vertex_rooms :
    D.nativeTreeCutHigh=⋃ a : R.ActiveVertex,D.nativeTreeCutHighVertexRoom a := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  ext x
  constructor
  · intro h
    let S := R.nativeActualSimplexAt x
    have data := nativeCutWeight_data (R:=R) S.property.2
    have some : ∃ i : K,0<nativeCutWeight (R:=R) x i := by
      by_contra! h'
      have all : ∀ i,nativeCutWeight (R:=R) x i=0 := fun i=>le_antisymm (h' i) (data.1 i)
      simp only [all,Finset.sum_const_zero,zero_ne_one] at data
      exact data.2.1
    obtain ⟨a,ha⟩ := some
    obtain ⟨b,_,big⟩ := Finset.exists_max_image (Finset.univ : Finset K)
      (nativeCutWeight (R:=R) x) ⟨a,Finset.mem_univ a⟩
    have pb : 0<nativeCutWeight (R:=R) x b := ha.trans_le (big a (Finset.mem_univ a))
    have bS := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 pb
    let v : R.ActiveVertex := ⟨b,R.everyFacePresent _ S.property.1 _ (singleton_subset_iff.mpr bS)⟩
    exact mem_iUnion.mpr ⟨v,h,fun i=>big i (Finset.mem_univ i)⟩
  · intro h
    obtain ⟨_,pay,_⟩ := mem_iUnion.mp h
    exact pay

theorem the_actual_closed_primal_edge_intersections_are_exactly_the_two_maximal_weight_rooms_at_their_common_middle_spoke
    (a b : R.ActiveVertex) (ne : a≠b) (x : X) :
    x∈D.nativeTreeCutHighVertexRoom a∩D.nativeTreeCutHighVertexRoom b ↔
      ∃ e : R.RealUnorientedEdge,e∈D.primal ∧ e.val={a.val,b.val} ∧
        nativeCutWeight (R:=R) x a.val=nativeCutWeight (R:=R) x b.val ∧
        (3:ℝ)/8≤nativeCutWeight (R:=R) x a.val := by
  classical
  let w := nativeCutWeight (R:=R) x
  have ab : a.val≠b.val := fun h=>ne (Subtype.ext h)
  have tw : w a.val+w b.val≤1 := by
    simpa only [Finset.sum_insert (by simp [ab] : a.val∉({b.val}:Finset K)),Finset.sum_singleton]
      using native_weight_partial_sum_le_one (R:=R) x ({a.val,b.val}:Finset K)
  have wireSum (e : R.RealUnorientedEdge) (s : e.val={a.val,b.val}) :
      D.nativeCutWireWeight x e=w a.val+w b.val := by
    let p := (D.vertexStart e).val
    let q := (D.vertexFinish e).val
    have h : ({p,q}:Set K)={a.val,b.val} := (D.vertexExact e).symm.trans s
    have atP : p∈({a.val,b.val}:Set K) := by rw [←h]; exact Or.inl rfl
    have atQ : q∈({a.val,b.val}:Set K) := by rw [←h]; exact Or.inr rfl
    have pq : p≠q := fun h=>D.vertexDistinct e (Subtype.ext h)
    change w p+w q=w a.val+w b.val
    rcases atP with v|v <;> rcases atQ with z|z
    · exact (pq (v.trans z.symm)).elim
    · rw [v,z]
    · rw [v,z,add_comm]
    · exact (pq (v.trans z.symm)).elim
  constructor
  · rintro ⟨⟨high,ma⟩,⟨_,mb⟩⟩
    have same : w a.val=w b.val := le_antisymm (mb a.val) (ma b.val)
    rcases high with ⟨i,big⟩|⟨e,ep,big⟩
    · have ba := ma i
      change (3:ℝ)/4≤w i at big
      linarith only [tw,same,ba,big]
    · let p := (D.vertexStart e).val
      let q := (D.vertexFinish e).val
      have pq : p≠q := fun h=>D.vertexDistinct e (Subtype.ext h)
      change (3:ℝ)/4≤w p+w q at big
      have mid : (3:ℝ)/8≤w a.val := by linarith only [big,ma p,ma q]
      have must (k : K) (hk : w k=w a.val) : k∈e.val := by
        by_contra absent
        have notp : k≠p := fun h=>absent (by rw [D.vertexExact]; exact Or.inl h)
        have notq : k≠q := fun h=>absent (by rw [D.vertexExact]; exact Or.inr h)
        have t := native_weight_partial_sum_le_one (R:=R) x ({k,p,q}:Finset K)
        rw [Finset.sum_insert (by simp [notp,notq]),Finset.sum_insert (by simp [pq]),
          Finset.sum_singleton] at t
        change w k+(w p+w q)≤1 at t
        linarith only [mid,big,t,hk]
      have both : ({a.val,b.val}:Set K)⊆e.val := by
        rintro i (rfl|rfl)
        · exact must a.val rfl
        · exact must b.val same.symm
      have cmp : ({a.val,b.val}:Set K)⊆{p,q} := (D.vertexExact e) ▸ both
      exact ⟨e,ep,(D.vertexExact e).trans (actual_cut_pair_label_set_subset_is_equality ab cmp).symm,same,mid⟩
  · rintro ⟨e,ep,shape,same,mid⟩
    have h : x∈D.nativeTreeCutHigh :=
      Or.inr ⟨e,ep,by rw [wireSum e shape]; linarith only [same,mid]⟩
    have maxAt (i : K) : w i≤w a.val := by
      by_cases ia : i=a.val
      · exact ia.symm ▸ le_rfl
      by_cases ib : i=b.val
      · exact ib.symm ▸ same.ge
      have t := native_weight_partial_sum_le_one (R:=R) x ({i,a.val,b.val}:Finset K)
      rw [Finset.sum_insert (by simp [ia,ib]),Finset.sum_insert (by simp [ab]),Finset.sum_singleton] at t
      change w i+(w a.val+w b.val)≤1 at t
      linarith only [t,mid,same]
    exact ⟨⟨h,maxAt⟩,⟨h,fun i=>(maxAt i).trans_eq same⟩⟩

theorem the_actual_low_cut_on_each_original_edge_is_its_middle_half_exactly_when_that_edge_is_dual
    (e : R.RealUnorientedEdge) {x : X} (hx : x∈R.nativeBarycentricCell e.val) :
    x∈D.nativeTreeCutLow ↔ e∈D.dual ∧
      (1:ℝ)/4≤nativeCutWeight (R:=R) x (D.vertexStart e).val ∧
      nativeCutWeight (R:=R) x (D.vertexStart e).val≤(3:ℝ)/4 := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := nativeCutWeight (R:=R) x
  let a := (D.vertexStart e).val
  let b := (D.vertexFinish e).val
  have ab : a≠b := fun h=>D.vertexDistinct e (Subtype.ext h)
  have shape : e.val=({a,b}:Set K) := D.vertexExact e
  have data := nativeCutWeight_data (R:=R) hx
  have off (i : K) (ia : i≠a) (ib : i≠b) : w i=0 := by
    apply data.2.2
    rw [shape]
    rintro (h|h)
    · exact ia h
    · exact ib h
  have total : w a+w b=1 := by
    have same : (∑ i∈({a,b}:Finset K),w i)=(∑ i,w i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact off i (fun h=>hi (by simp [h])) (fun h=>hi (by simp [h]))
    rw [Finset.sum_insert (by simp [ab]),Finset.sum_singleton] at same
    exact same.trans data.2.1
  constructor
  · rintro ⟨vertex,primal⟩
    have not : e∉D.primal := fun yes=>by
      have too := primal e yes
      change w a+w b≤(3:ℝ)/4 at too
      linarith only [too,total]
    exact ⟨(D.allRealEdges e).resolve_left not,by linarith only [total,vertex b],vertex a⟩
  · rintro ⟨de,lower,upper⟩
    have all (i : K) : w i≤(3:ℝ)/4 := by
      by_cases ia : i=a
      · exact ia.symm ▸ upper
      by_cases ib : i=b
      · rw [ib]
        linarith only [total,lower]
      rw [off i ia ib]
      norm_num
    refine ⟨all,?_⟩
    intro f pay
    let p := (D.vertexStart f).val
    let q := (D.vertexFinish f).val
    have pq : p≠q := fun h=>D.vertexDistinct f (Subtype.ext h)
    have diff : f≠e := fun h=>D.physicallyDisjoint e (h ▸ pay) de
    have gone : p∉e.val∨q∉e.val := by
      by_contra! h
      have s : ({p,q}:Set K)⊆{a,b} := by
        rintro z (rfl|rfl)
        · exact shape ▸ h.1
        · exact shape ▸ h.2
      exact diff (Subtype.ext ((D.vertexExact f).trans
        ((actual_cut_pair_label_set_subset_is_equality pq s).trans shape.symm)))
    change w p+w q≤(3:ℝ)/4
    rcases gone with gone|gone
    · rw [show w p=0 from data.2.2 p gone,zero_add]
      exact all q
    · rw [show w q=0 from data.2.2 q gone,add_zero]
      exact all p

end ActualNativeAngularTreeCotree

#print axioms ActualNativeAngularTreeCotree.the_native_primal_and_dual_three_quarter_tests_cover_the_same_carrier
#print axioms ActualNativeAngularTreeCotree.the_true_high_cut_is_the_union_of_its_closed_actual_maximal_weight_vertex_rooms
#print axioms ActualNativeAngularTreeCotree.the_actual_closed_primal_edge_intersections_are_exactly_the_two_maximal_weight_rooms_at_their_common_middle_spoke
#print axioms ActualNativeAngularTreeCotree.the_actual_low_cut_on_each_original_edge_is_its_middle_half_exactly_when_that_edge_is_dual
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
