import C30RSeatSpin.OriginalPhysicalTheSameMeasuredOldLapseAndItsOriginalCountedEndTracesPayTheWholeOriginalProjectiveGap

/-! The same genuine marked logarithmic products supply all forward
exhaustions directly.  An arbitrarily late common compact cut already
bounds every separately chosen real truncation.  The proof compares
the actual sets, before any metric, cutoff energy or choice of a normal.
The actual individual truncations are therefore usable by both branches. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_the_actual_common_cofinal_cuts_of_one_marked_harmonic_and_log_roster_pay_all_separately_truncated_compact_cores
    {Y I : Type*} [TopologicalSpace Y] [Fintype I]
    {A : I→Type*} [∀i,TopologicalSpace (A i)]
    (k : OpenPartialHomeomorph Y SpaceModel) (J : ∀i,OpenPartialHomeomorph Y (ℝ×A i)) :
    let T : Option I→ℕ→Set Y := fun
      | none,n=>{q | q∈k.source ∧ Real.exp (n:ℝ)<‖k q‖}
      | some i,n=>{q | q∈(J i).source ∧ (n:ℝ)<((J i) q).1}
    (∀ᶠ n in atTop,IsCompact (⋃ i,T i n)ᶜ) →
    ∀ (r:ℝ) (d:I→ℝ), IsCompact {q:Y|¬(q∈k.source ∧ r<‖k q‖) ∧
      ∀ i,¬(q∈(J i).source ∧ d i<((J i) q).1)} := by
  classical
  intro T common r d
  obtain ⟨m,hm⟩ := eventually_atTop.1 common
  let R := max r 1
  have Rp : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log R)
  choose c hc using (fun i:I=>exists_nat_gt (d i))
  let M := max m (max n (Finset.univ.sup c))
  have hnM : n≤M := (le_max_left _ _).trans (le_max_right _ _)
  have ec : R<Real.exp (M:ℝ) := by
    have h : Real.log R<(M:ℝ) := hn.trans_le (by exact_mod_cast hnM)
    have h' := Real.exp_lt_exp.mpr h
    rwa [Real.exp_log Rp] at h'
  let outer : Set Y := {q | q∈k.source ∧ r<‖k q‖}
  let inner (i:I) : Set Y := {q | q∈(J i).source ∧ d i<((J i) q).1}
  have oO : IsOpen outer := k.continuousOn.norm.isOpen_inter_preimage k.open_source isOpen_Ioi
  have oI (i:I) : IsOpen (inner i) :=
    (J i).continuousOn.fst.isOpen_inter_preimage (J i).open_source isOpen_Ioi
  let C := (outer ∪ ⋃i,inner i)ᶜ
  have exactC : {q:Y|¬(q∈k.source ∧ r<‖k q‖) ∧ ∀ i,¬(q∈(J i).source ∧ d i<((J i) q).1)}=C := by
    ext q
    simp only [C,outer,inner,mem_setOf_eq,mem_compl_iff,mem_union,mem_iUnion,not_or,not_exists]
  rw [exactC]
  apply (hm M (le_max_left _ _)).of_isClosed_subset (oO.union (isOpen_iUnion oI)).isClosed_compl
  intro q hq h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  apply hq
  cases j with
  | none =>
    change q∈k.source ∧ Real.exp (M:ℝ)<‖k q‖ at hj
    exact Or.inl ⟨hj.1,((le_max_left r 1).trans_lt ec).trans hj.2⟩
  | some i =>
    change q∈(J i).source ∧ (M:ℝ)<((J i) q).1 at hj
    have cM : c i≤M := (Finset.le_sup (f:=c) (Finset.mem_univ i)).trans
      ((le_max_right n (Finset.univ.sup c)).trans (le_max_right m _))
    have eq : (c i:ℝ)≤(M:ℝ) := by exact_mod_cast cM
    exact Or.inr (mem_iUnion.mpr ⟨i,hj.1,(hc i).trans (eq.trans_lt hj.2)⟩)

theorem rest_mass_the_exact_same_physical_inner_products_provide_their_nonempty_nested_open_tails_and_the_actual_cofinal_compact_cores
    {Y I : Type*} [TopologicalSpace Y] [Fintype I]
    {A : I→Type*} [∀i,TopologicalSpace (A i)]
    (k : OpenPartialHomeomorph Y SpaceModel) (J : ∀i,OpenPartialHomeomorph Y (ℝ×A i))
    (lo start : I→ℝ) (R : ℝ) (hasAngle : ∀i,Nonempty (A i))
    (target : ∀i,(J i).target=Ioi (lo i) ×ˢ (univ : Set (A i)))
    (separate : Pairwise (fun i j=>Disjoint (J i).source (J j).source)) :
    let T : Option I→ℕ→Set Y := fun
      | none,n=>{q | q∈k.source ∧ Real.exp (n:ℝ)<‖k q‖}
      | some i,n=>{q | q∈(J i).source ∧ (n:ℝ)<((J i) q).1}
    let Inn := fun i (n:ℕ)=>{q:Y | q∈(J i).source ∧ start i+(n:ℝ)<((J i) q).1}
    let Out := fun (n:ℕ)=>{q:Y | q∈k.source ∧ R+(n:ℝ)<‖k q‖}
    (∀ᶠ n in atTop,IsCompact (⋃ i,T i n)ᶜ) →
    (∀i,Antitone (Inn i)) ∧ Antitone Out ∧ (∀i n,IsOpen (Inn i n)) ∧ (∀n,IsOpen (Out n)) ∧
    (∀i n,(Inn i n).Nonempty) ∧ (∀i j,i≠j→∀n,Disjoint (Inn i n) (Inn j n)) ∧
    (∀n,IsCompact ((⋃i,Inn i n)∪Out n)ᶜ) := by
  classical
  intro T Inn Out common
  have comp := rest_mass_the_actual_common_cofinal_cuts_of_one_marked_harmonic_and_log_roster_pay_all_separately_truncated_compact_cores
    k J common
  have oi (i:I) (n:ℕ) : IsOpen (Inn i n) :=
    (J i).continuousOn.fst.isOpen_inter_preimage (J i).open_source isOpen_Ioi
  have oo (n:ℕ) : IsOpen (Out n) :=
    k.continuousOn.norm.isOpen_inter_preimage k.open_source isOpen_Ioi
  refine ⟨?_,?_,oi,oo,?_,?_,?_⟩
  · intro i n m nm q h
    have le : start i+(n:ℝ)≤start i+(m:ℝ) := by linarith only [show (n:ℝ)≤m from Nat.cast_le.mpr nm]
    exact ⟨h.1,le.trans_lt h.2⟩
  · intro n m nm q h
    have le : R+(n:ℝ)≤R+(m:ℝ) := by linarith only [show (n:ℝ)≤m from Nat.cast_le.mpr nm]
    exact ⟨h.1,le.trans_lt h.2⟩
  · intro i n
    let a := max (lo i) (start i+(n:ℝ))+1
    let y := Classical.choice (hasAngle i)
    have t : (a,y)∈(J i).target := by
      rw [target i]
      refine ⟨?_,mem_univ _⟩
      change lo i<a
      exact (le_max_left _ _).trans_lt (lt_add_one _)
    refine ⟨(J i).symm (a,y),(J i).map_target t,?_⟩
    change start i+(n:ℝ)<((J i) ((J i).symm (a,y))).1
    rw [(J i).right_inv t]
    exact (le_max_right _ _).trans_lt (lt_add_one _)
  · intro i j ij n
    exact (separate ij).mono (fun _ h=>h.1) (fun _ h=>h.1)
  · intro n
    have q := comp (R+(n:ℝ)) (fun i=>start i+(n:ℝ))
    convert q using 1
    ext y
    simp only [Inn,Out,mem_compl_iff,mem_union,mem_iUnion,mem_setOf_eq,not_or,not_exists,and_comm]

#print axioms rest_mass_the_actual_common_cofinal_cuts_of_one_marked_harmonic_and_log_roster_pay_all_separately_truncated_compact_cores
#print axioms rest_mass_the_exact_same_physical_inner_products_provide_their_nonempty_nested_open_tails_and_the_actual_cofinal_compact_cores
end
end EMClassification.Tod3.RestHarmonic
