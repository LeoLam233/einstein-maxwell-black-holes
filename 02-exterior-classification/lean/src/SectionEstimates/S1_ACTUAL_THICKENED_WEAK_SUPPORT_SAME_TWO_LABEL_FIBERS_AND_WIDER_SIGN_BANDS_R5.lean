import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_DISCHARGES_THE_REAL_SEPARATED_LIMIT_BRIDGE_R5
import TOD4_TOD5_S1_ACTUAL_BOUNDED_WIDER_WORDS_PRODUCE_ONE_TRUE_SEPARATED_CAUSAL_BRIDGE_R3
import TOD4_S1_ACTUAL_COMPACT_NO_BRIDGE_PRODUCES_TRUE_WIDER_SIGN_BANDS_R6
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_BRANCH_PAIR_R9

open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [SecondCountableTopology M] in
/-- The old separated copy has at most the same two labels
over any actual event. The corresponding statement is used
only on that closed copy, not on an entire wider flow tube. -/
theorem ClassificationInput.actualS1_same_inward_copy_is_at_most_two_over_each_true_original_event
    (H : ClassificationInput (M:=M) (S:=S)) {X : Type*}
    (K : Set (ActualS1OriginalLabel H)) (i : K→X) (π : X→M)
    (read : ∀ x : K,π (i x)=x.val.point) :
    ∀ p∈π '' range i,∃ a b : X,∀ z∈range i,π z=p→z=a∨z=b := by
  classical
  rintro p ⟨_,⟨x,rfl⟩,Xp⟩
  have xp : x.val.point=p := (read x).symm.trans Xp
  have C : p∈closure H.outside := xp ▸ original_actual_side_germ_base_point_in_exterior_closure H.outside x.val
  obtain ⟨D⟩ := H.original_exterior_actual_local_branch_pair_at_all_closure C
  by_cases J : ∀ z∈range i,π z=p→z=i x
  · exact ⟨i x,i x,fun z Z P=>Or.inl (J z Z P)⟩
  · push Not at J
    obtain ⟨_,⟨y,rfl⟩,Yp,Ne⟩ := J
    have yp : y.val.point=p := (read y).symm.trans Yp
    refine ⟨i x,i y,?_⟩
    rintro _ ⟨z,rfl⟩ Zp
    have zp : z.val.point=p := (read z).symm.trans Zp
    rcases original_actual_separated_projection_no_three_distinct_labels
      H.outside p D x.val y.val z.val xp yp zp with E|(E|E)
    · exact (Ne (congrArg i (Subtype.ext E.symm))).elim
    · exact Or.inl (congrArg i (Subtype.ext E.symm))
    · exact Or.inr (congrArg i (Subtype.ext E.symm))

set_option maxHeartbeats 4200000 in
/-- No true bridge between the original labelled weak support's
signed bands persists as no sufficiently short widened bridge
in one actual separated thickening. The proof keeps exactly
the same source lift and its physical word at all parameters;
it never infers a lift from a physical curve alone. -/
theorem ClassificationInput.actualS1_canonical_weak_support_excludes_all_wider_bridges_in_one_true_source_neighbourhood
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (Aa : a∈H.cutInExterior)
    (S0 : ActualS1RetainedOriginalSides H a)
    (V : (x : M)→TVec x) (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K Z : Set M) (KC : IsCompact K) (ZK : Z⊆K)
    (VF : ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x))
    (ε B : ℝ) (ε0 : 0<ε)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n<B)
    {X : Type*} [MetricSpace X] (L : Set (ActualS1OriginalLabel H))
    (i : L→X) (IE : IsClosedEmbedding i) (π : X→M) (πc : Continuous π)
    (read : ∀ x : L,π (i x)=x.val.point)
    (LG : L⊆actualS1OriginalLabelledWeakSupport H a S0)
    (Kc : IsCompact (range i)) (C A₀ A₁ : Set X) (Cc : IsCompact C) (KCx : range i⊆interior C)
    (PC : MapsTo π C Z)
    (A₀c : IsCompact A₀) (A₁c : IsCompact A₁) (A₀K : A₀⊆range i) (A₁K : A₁⊆range i)
    (AD : Disjoint A₀ A₁)
    (left : ∀ x : L,i x∈A₀→x.val∈actualS1OriginalLabelledOldSideBand H a S0.future)
    (right : ∀ x : L,i x∈A₁→x.val∈actualS1OriginalLabelledOldSideBand H a S0.past) :
    ∃ C' F' P' : Set X,∃ e>0,e≤ε ∧
      IsCompact C' ∧ range i⊆interior C' ∧ C'⊆C ∧
      IsCompact F' ∧ IsCompact P' ∧ A₀⊆interior F' ∧ A₁⊆interior P' ∧ Disjoint F' P' ∧
      ∀ (W : ActualS1WidenedFiniteUnitWord H V e K) (b : ℝ→X),
        Continuous b→MapsTo b (Icc (0:ℝ) (W.t W.n)) C'→
        EqOn (π∘b) W.curve (Icc (0:ℝ) (W.t W.n))→b 0∈F'→b (W.t W.n)∉P' := by
  classical
  let raw := fun x : K=>Classical.choice
    (H.actualS1_original_frozen_clock_room_at_same_event V x.val VS (VF x.val x.property))
  obtain ⟨Q,χ,SC,full,E⟩ :=
    actualS1_original_compact_has_finite_native_observation_with_centers_inside K KC
      (fun p=>(raw p).P) (fun p=>(raw p).Po) (fun p=>(raw p).pP) (fun p=>(raw p).Ps)
  let I := {q // q∈Q}
  let p := fun j : I=>j.val.val
  let room : ∀ j : I,ActualS1OriginalFrozenClockRoom H V (p j) := fun j=>raw j.val
  obtain ⟨U,UM,UC,_,Uopen⟩ := actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    (range i) C Kc Cc KCx id continuous_id.continuousOn (fun _ _ _ _ eq=>eq)
  obtain ⟨F,FM,FC,Feq,Fopen⟩ := actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    A₀ C A₀c Cc (A₀K.trans KCx) id continuous_id.continuousOn (fun _ _ _ _ eq=>eq)
  obtain ⟨P,PM,Pc,Peq,Popen⟩ := actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    A₁ C A₁c Cc (A₁K.trans KCx) id continuous_id.continuousOn (fun _ _ _ _ eq=>eq)
  have D : Disjoint (⋂ n,F n) (⋂ n,P n) := by rw [Feq,Peq]; exact AD
  obtain ⟨k,DK⟩ := actualS1_antitone_compact_original_bands_are_disjoint_at_one_index F P FM PM
    (fun n=>(FC n).1) (fun n=>(Pc n).1) D
  let G₀ := fun n=>F n∩F k
  let G₁ := fun n=>P n∩P k
  let δ := fun n : ℕ=>ε*actualS1WiderConePrice n
  have δe (n : ℕ) : δ n≤ε := by
    unfold δ actualS1WiderConePrice
    exact mul_le_of_le_one_right ε0.le (div_le_one_of_le₀
      (by have q : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n; linarith only [q]) (by positivity))
  have δ0 (n : ℕ) : 0<δ n := by unfold δ actualS1WiderConePrice; positivity
  have δL : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,actualS1WiderConePrice,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε :
        Tendsto (fun n : ℕ=>ε*(1/((n:ℝ)+1))) atTop (𝓝 (ε*0)))
  have KT (x : M) (X : x∈K) : H.g x (V x) (V x)<0 := (VF x X).1
  by_contra failure
  have bad (n : ℕ) : ∃ (W : ActualS1WidenedFiniteUnitWord H V (δ n) K) (b : ℝ→X),
      Continuous b ∧ MapsTo b (Icc (0:ℝ) (W.t W.n)) (U n) ∧
      EqOn (π∘b) W.curve (Icc (0:ℝ) (W.t W.n)) ∧ b 0∈G₀ n ∧ b (W.t W.n)∈G₁ n := by
    by_contra no
    refine failure ⟨U n,G₀ n,G₁ n,δ n,δ0 n,δe n,(UC n).1,(UC n).2.1,(UC n).2.2,
      (FC n).1.inter_right (FC k).1.isClosed,(Pc n).1.inter_right (Pc k).1.isClosed,
      ?_,?_,DK.mono inter_subset_right inter_subset_right,?_⟩
    · rw [show interior (G₀ n)=interior (F n)∩interior (F k) from interior_inter]
      exact fun x X=>⟨(FC n).2.1 X,(FC k).2.1 X⟩
    · rw [show interior (G₁ n)=interior (P n)∩interior (P k) from interior_inter]
      exact fun x X=>⟨(Pc n).2.1 X,(Pc k).2.1 X⟩
    · exact fun W b C D E F P=>no ⟨W,b,C,D,E,F,P⟩
  choose W b bc BU wb Bf Bp using bad
  let d := fun n=>(W n).t (W n).n
  have d0 (n : ℕ) : 0≤d n := by
    change 0≤(W n).t (W n).n
    rw [←(W n).t0]
    exact (W n).mono (Nat.zero_le (W n).n)
  let R := max B 0
  have R0 : 0≤R := le_max_right _ _
  have Wcap (n : ℕ) : d n≤R := by
    let w := (W n).sameWordWiderAperture (δ0 n).le (δe n) KT
    have C : MapsTo w.curve (Icc (0:ℝ) (w.t w.n)) Z := by
      intro t T
      have E : π (b n t)=w.curve t := wb n T
      exact E ▸ PC ((UC n).2.2 (BU n T))
    exact ((cap w C).le : d n≤B).trans (le_max_left _ _)
  let J := Set.Icc (0:ℝ) R
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let cl := fun n t=>actualS1FiniteArcClockClamp (d n) (d0 n) t
  let γ := fun n (t : J)=>b n (cl n t.val).val
  have γc (n : ℕ) : Continuous (γ n) := (bc n).comp
    (continuous_subtype_val.comp ((actualS1_finite_arc_clock_clamp_lipschitz (d n) (d0 n)).continuous.comp
      continuous_subtype_val))
  have γC (n : ℕ) (t : J) : γ n t∈C := (UC n).2.2 (BU n (cl n t.val).property)
  obtain ⟨B',B'bd⟩ : BddAbove ((fun a : X×X=>dist a.1 a.2) '' (C×ˢC)) :=
    ((Cc.prod Cc).image (continuous_fst.dist continuous_snd)).bddAbove
  have bd (n : ℕ) (s t : J) : dist (γ n s) (γ n t)≤B' :=
    B'bd ⟨(γ n s,γ n t),⟨γC n s,γC n t⟩,rfl⟩
  let u := fun n=>BoundedContinuousFunction.mkOfBound (⟨γ n,γc n⟩ : C(J,X)) B' (bd n)
  have near (O : Set X) (Oo : IsOpen O) (KO : range i⊆O) : ∀ᶠ n in atTop,∀ t,u n t∈O := by
    obtain ⟨j,J⟩ := Uopen O Oo KO
    filter_upwards [eventually_ge_atTop j] with n N t
    exact J (UM N (BU n (cl n t.val).property))
  have beg (O : Set X) (Oo : IsOpen O) (AO : A₀⊆O) :
      ∀ᶠ n in atTop,u n ⟨0,le_rfl,R0⟩∈O := by
    obtain ⟨j,J⟩ := Fopen O Oo AO
    filter_upwards [eventually_ge_atTop j] with n N
    change b n (cl n 0).val∈O
    rw [show cl n 0=⟨0,le_rfl,d0 n⟩ from actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ _]
    exact J (FM N (Bf n).1)
  have endp (O : Set X) (Oo : IsOpen O) (AO : A₁⊆O) :
      ∀ᶠ n in atTop,u n ⟨d n,d0 n,Wcap n⟩∈O := by
    obtain ⟨j,J⟩ := Popen O Oo AO
    filter_upwards [eventually_ge_atTop j] with n N
    change b n (cl n (d n)).val∈O
    rw [show cl n (d n)=⟨d n,d0 n,le_rfl⟩ from actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ _]
    exact J (PM N (Bp n).1)
  obtain ⟨b,l,bc,BF,BP,BK,BA⟩ :=
    H.actualS1_same_widened_physical_words_and_separated_source_give_own_label_causal_bridge
      V VS K KC KT p room χ (fun j=>(SC j).1) (fun j=>(SC j).2.2.1) full E R R0 δ (fun n=>(δ0 n).le)
      δL W Wcap (range i) C A₀ A₁ Kc Cc (KCx.trans interior_subset) A₀c.isClosed A₁c.isClosed AD
      π πc (PC.mono_right ZK)
      (H.actualS1_same_inward_copy_is_at_most_two_over_each_true_original_event L i π read)
      u (fun n t=>(UC n).2.2 (BU n (cl n t.val).property))
      (fun n t=>wb n (cl n t.val).property) near beg endp
  exact H.actualS1_true_inward_copy_of_canonical_weak_support_has_no_separated_bridge
    a Aa S0 L LG i IE π read A₀ A₁ left right bc BK BA BF BP

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_inward_copy_is_at_most_two_over_each_true_original_event
#print axioms EMClassification.ClassificationInput.actualS1_canonical_weak_support_excludes_all_wider_bridges_in_one_true_source_neighbourhood
