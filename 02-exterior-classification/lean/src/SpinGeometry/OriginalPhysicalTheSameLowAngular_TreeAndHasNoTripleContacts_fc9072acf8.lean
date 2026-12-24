import C30RSeatSpin.OriginalPhysicalEveryTrueLowDualTriangleIsAClosedDiskOnTheSamePhysicalCarrierWithItsOwnCutLevelAndAllNativeEdgeContactsR2
import Mathlib.Data.Set.Card

/-! The actual low disk roster covers the whole lower half, and the
physical intersection of two distinct disks is exactly their own
dual middle edge. A third disk cannot touch that edge at any point of
the middle interval. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
universe u
variable {X K : Type u} [TopologicalSpace X]
variable {R : ActualOriginalAngularFiniteSimplicialRealization K X}
namespace ActualNativeAngularTreeCotree
variable (D : ActualNativeAngularTreeCotree R)

private theorem actual_label_triple_contains_exactly_three
    [Finite K] {a b c : K} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ({a,b,c}:Set K).ncard=3 := by
  rw [Set.ncard_insert_of_notMem (by
    rintro (h|h)
    · exact ab h
    · exact ac h),Set.ncard_pair bc]

private theorem actual_three_original_labels_inside_one_native_simplex_name_that_whole_simplex
    {S : Set K} (hs : S∈R.complex) {a b c : K} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (h : ({a,b,c}:Set K)⊆S) : S={a,b,c} := by
  letI : Finite K := R.labelsFinite
  obtain ⟨p,q,r,atMost⟩ := R.atMostTwoDimensional S hs
  have L : S.ncard≤({p,q,r}:Set K).ncard := Set.ncard_mono atMost
  have U : ({p,q,r}:Set K).ncard≤3 := by
    calc
      _≤({q,r}:Set K).ncard+1 := Set.ncard_insert_le _ _
      _≤({r}:Set K).ncard+2 := by have h := Set.ncard_insert_le q ({r}:Set K); omega
      _=3 := by simp
  exact (Set.eq_of_subset_of_ncard_le h
    (U.trans' L |>.trans_eq (actual_label_triple_contains_exactly_three ab ac bc).symm)).symm

private theorem native_low_weight_has_two_distinct_positive_original_labels
    {x : X} (hx : x∈D.nativeTreeCutLow) :
    ∃ a b : K,a≠b ∧ 0<nativeCutWeight (R:=R) x a ∧ 0<nativeCutWeight (R:=R) x b := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := nativeCutWeight (R:=R) x
  have data := nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x).property.2
  have one : ∃ a : K,0<w a := by
    by_contra! off
    have zero : ∀i,w i=0 := fun i=>le_antisymm (off i) (data.1 i)
    have h : (∑i,w i)=1 := data.2.1
    simp [zero] at h
  obtain ⟨a,pa⟩ := one
  have more : ∃b : K,b≠a ∧ 0<w b := by
    by_contra no
    have zero (b : K) (ba : b≠a) : w b=0 :=
      le_antisymm (le_of_not_gt (fun pb=>no ⟨b,ba,pb⟩)) (data.1 b)
    have single : (∑ i,w i)=w a :=
      Finset.sum_eq_single a (fun i _ hi=>zero i hi) (fun out=>(out (Finset.mem_univ a)).elim)
    have value : w a=1 := single.symm.trans data.2.1
    have low : w a≤(3:ℝ)/4 := hx.1 a
    linarith only [value,low]
  obtain ⟨b,ba,pb⟩ := more
  exact ⟨a,b,ba.symm,pa,pb⟩

private theorem native_cut_carries_a_label_pair_as_an_exact_edge_when_both_are_positive_in_one_cell
    {x : X} {S : Set K} (hs : S∈R.complex) (hx : x∈R.nativeBarycentricCell S)
    {a b : K} (ab : a≠b)
    (pa : 0<nativeCutWeight (R:=R) x a) (pb : 0<nativeCutWeight (R:=R) x b) :
    ∃e : R.RealUnorientedEdge,e.val={a,b} ∧ e.val⊆S := by
  have sa := R.nativePositiveLabel_is_in_every_true_simplex_carrier hx pa
  have sb := R.nativePositiveLabel_is_in_every_true_simplex_carrier hx pb
  have h : ({a,b}:Set K)⊆S := by
    rintro k (rfl|rfl)
    · exact sa
    · exact sb
  exact ⟨⟨{a,b},R.everyFacePresent S hs _ h,a,b,ab,rfl⟩,rfl,h⟩

private theorem native_cell_mono_cut {S T : Set K} (h : S⊆T) :
    R.nativeBarycentricCell S⊆R.nativeBarycentricCell T :=
  preimage_mono (convexHull_mono (image_mono h))

private theorem native_cut_reads_the_actual_cell_if_every_weight_off_its_labels_is_zero {x : X} {S : Set K}
    (off : ∀i∉S,nativeCutWeight (R:=R) x i=0) :
    x∈R.nativeBarycentricCell S := by
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  have data := nativeCutWeight_data (R:=R) (R.nativeActualSimplexAt x).property.2
  exact (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support S)
    (R.sameCarrier x).val).2 ⟨data.1,data.2.1,off⟩

theorem the_actual_low_disk_roster_covers_its_entire_three_quarter_low_half :
    D.nativeTreeCutLow=⋃ t : R.NativeClosedTriangle,D.nativeTreeCutLowFaceRoom t := by
  classical
  ext x
  constructor
  · intro hx
    let S := R.nativeActualSimplexAt x
    obtain ⟨a,b,ab,pa,pb⟩ := D.native_low_weight_has_two_distinct_positive_original_labels hx
    obtain ⟨e,shape,es⟩ := native_cut_carries_a_label_pair_as_an_exact_edge_when_both_are_positive_in_one_cell
      S.property.1 S.property.2 ab pa pb
    have data := nativeCutWeight_data (R:=R) S.property.2
    by_cases more : ∃ c∉e.val,0<nativeCutWeight (R:=R) x c
    · obtain ⟨c,hc,pc⟩ := more
      have ac : a≠c := fun h=>hc (shape.symm ▸ (show c∈({a,b}:Set K) from Or.inl h.symm))
      have bc : b≠c := fun h=>hc (shape.symm ▸ (show c∈({a,b}:Set K) from Or.inr h.symm))
      have sa := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 pa
      have sb := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 pb
      have sc := R.nativePositiveLabel_is_in_every_true_simplex_carrier S.property.2 pc
      have h : ({a,b,c}:Set K)⊆S.val := by
        rintro j (rfl|rfl|rfl)
        · exact sa
        · exact sb
        · exact sc
      have hit := actual_three_original_labels_inside_one_native_simplex_name_that_whole_simplex S.property.1
        ab ac bc h
      let t : R.NativeClosedTriangle := ⟨S.val,S.property.1,a,b,c,ab,ac,bc,hit⟩
      exact mem_iUnion.mpr ⟨t,S.property.2,hx⟩
    · have ex : x∈R.nativeBarycentricCell e.val := native_cut_reads_the_actual_cell_if_every_weight_off_its_labels_is_zero
          (fun j hj=>le_antisymm (le_of_not_gt (fun pos=>more ⟨j,hj,pos⟩)) (data.1 j))
      have inside := (D.faceExact e (D.faceFirst e)).2 (Or.inl rfl)
      exact mem_iUnion.mpr ⟨D.faceFirst e,native_cell_mono_cut inside ex,hx⟩
  · intro h
    obtain ⟨t,_,pay⟩ := mem_iUnion.mp h
    exact pay

theorem the_same_two_distinct_actual_low_face_disks_meet_exactly_along_their_own_dual_middle_edge
    (t u : R.NativeClosedTriangle) (tu : t≠u) (x : X) :
    x∈D.nativeTreeCutLowFaceRoom t∩D.nativeTreeCutLowFaceRoom u ↔
      ∃ e : R.RealUnorientedEdge,e∈D.dual ∧
        ((t=D.faceFirst e ∧ u=D.faceSecond e) ∨ (t=D.faceSecond e ∧ u=D.faceFirst e)) ∧
        x∈R.nativeBarycentricCell e.val ∧
        (1:ℝ)/4≤nativeCutWeight (R:=R) x (D.vertexStart e).val ∧
        nativeCutWeight (R:=R) x (D.vertexStart e).val≤(3:ℝ)/4 := by
  classical
  constructor
  · rintro ⟨⟨tx,low⟩,⟨ux,_⟩⟩
    obtain ⟨a,b,ab,pa,pb⟩ := D.native_low_weight_has_two_distinct_positive_original_labels low
    obtain ⟨e,shape,et⟩ := native_cut_carries_a_label_pair_as_an_exact_edge_when_both_are_positive_in_one_cell
      t.property.1 tx ab pa pb
    have sa := R.nativePositiveLabel_is_in_every_true_simplex_carrier tx pa
    have sb := R.nativePositiveLabel_is_in_every_true_simplex_carrier tx pb
    have ua := R.nativePositiveLabel_is_in_every_true_simplex_carrier ux pa
    have ub := R.nativePositiveLabel_is_in_every_true_simplex_carrier ux pb
    have eu : e.val⊆u.val := by
      rw [shape]
      rintro j (rfl|rfl)
      · exact ua
      · exact ub
    have read : (t=D.faceFirst e ∧ u=D.faceSecond e) ∨ (t=D.faceSecond e ∧ u=D.faceFirst e) := by
      rcases (D.faceExact e t).1 et with l|l <;> rcases (D.faceExact e u).1 eu with r|r
      · exact (tu (l.trans r.symm)).elim
      · exact Or.inl ⟨l,r⟩
      · exact Or.inr ⟨l,r⟩
      · exact (tu (l.trans r.symm)).elim
    have data := nativeCutWeight_data (R:=R) tx
    have support : ∀i∉e.val,nativeCutWeight (R:=R) x i=0 := by
      intro c hc
      refine le_antisymm (le_of_not_gt (fun pc=>?_)) (data.1 c)
      have ac : a≠c := fun h=>hc (shape.symm ▸ (show c∈({a,b}:Set K) from Or.inl h.symm))
      have bc : b≠c := fun h=>hc (shape.symm ▸ (show c∈({a,b}:Set K) from Or.inr h.symm))
      have ct := R.nativePositiveLabel_is_in_every_true_simplex_carrier tx pc
      have cu := R.nativePositiveLabel_is_in_every_true_simplex_carrier ux pc
      have xt : ({a,b,c}:Set K)⊆t.val := by
        rintro j (rfl|rfl|rfl)
        · exact sa
        · exact sb
        · exact ct
      have xu : ({a,b,c}:Set K)⊆u.val := by
        rintro j (rfl|rfl|rfl)
        · exact ua
        · exact ub
        · exact cu
      exact tu (Subtype.ext
        ((actual_three_original_labels_inside_one_native_simplex_name_that_whole_simplex t.property.1 ab ac bc xt).trans
        (actual_three_original_labels_inside_one_native_simplex_name_that_whole_simplex u.property.1 ab ac bc xu).symm))
    have hit := native_cut_reads_the_actual_cell_if_every_weight_off_its_labels_is_zero support
    obtain ⟨dual,a0,a1⟩ := (D.the_actual_low_cut_on_each_original_edge_is_its_middle_half_exactly_when_that_edge_is_dual e hit).1 low
    exact ⟨e,dual,read,hit,a0,a1⟩
  · rintro ⟨e,dual,read,hit,a0,a1⟩
    have low := (D.the_actual_low_cut_on_each_original_edge_is_its_middle_half_exactly_when_that_edge_is_dual e hit).2
      ⟨dual,a0,a1⟩
    rcases read with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨⟨native_cell_mono_cut ((D.faceExact e t).2 (Or.inl l)) hit,low⟩,
        ⟨native_cell_mono_cut ((D.faceExact e u).2 (Or.inr r)) hit,low⟩⟩
    · exact ⟨⟨native_cell_mono_cut ((D.faceExact e t).2 (Or.inr l)) hit,low⟩,
        ⟨native_cell_mono_cut ((D.faceExact e u).2 (Or.inl r)) hit,low⟩⟩

end ActualNativeAngularTreeCotree
#print axioms ActualNativeAngularTreeCotree.the_actual_low_disk_roster_covers_its_entire_three_quarter_low_half
#print axioms ActualNativeAngularTreeCotree.the_same_two_distinct_actual_low_face_disks_meet_exactly_along_their_own_dual_middle_edge
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
