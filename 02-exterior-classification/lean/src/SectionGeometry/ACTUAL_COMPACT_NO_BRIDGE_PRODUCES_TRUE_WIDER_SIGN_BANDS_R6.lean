import TOD4_S1_ACTUAL_SAME_BOUNDED_WIDER_WORDS_GIVE_ORIGINAL_BAND_BRIDGE_R5
import TOD4_S1_ACTUAL_SAME_UNIT_WORD_MONOTONE_WIDER_APERTURE_R2
import TOD4_S1_ACTUAL_NESTED_COMPACT_PHYSICAL_BANDS_SEPARATE
import TOD4_S1_ACTUAL_ORIGINAL_COMPACT_LACK_OF_ORBITS_BOUNDS_WIDER_UNIT_WORDS_R3

open Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1800000 in
/-- After the original length exclusion, original causal separation
of two compact bands persists under a common small widening and a
common compact thickening. The argument uses the same bounded native
arcs and their moving end times, not a preselected time in the limit. -/
theorem ClassificationInput.actualS1_actual_separation_persists_in_same_wider_compact_neighborhood
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K Γ Z A₀ A₁ : Set M) (KC : IsCompact K) (ΓC : IsCompact Γ) (ZC : IsCompact Z)
    (ZK : Z⊆K) (ΓZ : Γ⊆interior Z) (ΓK : Γ⊆interior K)
    (VF : ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x))
    (A₀C : IsCompact A₀) (A₁C : IsCompact A₁) (A₀Γ : A₀⊆Γ) (A₁Γ : A₁⊆Γ) (AD : Disjoint A₀ A₁)
    (e B : ℝ) (e0 : 0<e)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V e K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n<B)
    (no : ¬∃ (c : ℝ→M) (l : ℝ),ActualS1SameOriginalRoughCausalArc H Γ c l ∧ c 0∈A₀ ∧ c l∈A₁) :
    ∃ Z' A₀' A₁' : Set M,∃ ε>0,ε≤e ∧ IsCompact Z' ∧ Γ⊆interior Z' ∧ Z'⊆Z ∧
      IsCompact A₀' ∧ IsCompact A₁' ∧ A₀⊆interior A₀' ∧ A₁⊆interior A₁' ∧
      Disjoint A₀' A₁' ∧
      ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
        MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z'→W.curve 0∈A₀'→W.curve (W.t W.n)∉A₁' := by
  classical
  let raw := fun p : K=>Classical.choice
    (H.actualS1_original_frozen_clock_room_at_same_event V p.val VS (VF p.val p.property))
  obtain ⟨N,χ,SC,full,EF⟩ :=
    Tod4.actualS1_original_compact_has_finite_native_observation_with_centers_inside K KC
      (fun p=>(raw p).P) (fun p=>(raw p).Po) (fun p=>(raw p).pP) (fun p=>(raw p).Ps)
  let I := {p // p∈N}
  let p := fun i : I=>i.val.val
  let room : ∀ i : I,ActualS1OriginalFrozenClockRoom H V (p i) := fun i=>raw i.val
  let F := Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))
  have supp (i : I) : tsupport (χ i)⊆(room i).P := (SC i).2.2.1
  have E : Topology.IsClosedEmbedding (F∘Subtype.val : K→_) := EF
  have Fc : ContinuousOn F K := continuousOn_iff_continuous_domRestrict.mpr E.isEmbedding.continuous
  have Fj : InjOn F K := by
    intro x X y Y eq
    exact congrArg Subtype.val (E.isEmbedding.injective (show F (⟨x,X⟩ : K).val=F (⟨y,Y⟩ : K).val from eq))
  obtain ⟨U,UM,UC,Ueq,_⟩ := Tod4.actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    Γ K ΓC KC ΓK F Fc Fj
  obtain ⟨F₀,FM,FC,Feq,_⟩ := Tod4.actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    A₀ K A₀C KC (A₀Γ.trans ΓK) F Fc Fj
  obtain ⟨P₀,PM,PC,Peq,_⟩ := Tod4.actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    A₁ K A₁C KC (A₁Γ.trans ΓK) F Fc Fj
  have D₀ : Disjoint (⋂ n,F₀ n) (⋂ n,P₀ n) := by rw [Feq,Peq]; exact AD
  obtain ⟨k,KD⟩ := Tod4.actualS1_antitone_compact_original_bands_are_disjoint_at_one_index F₀ P₀ FM PM
    (fun n=>(FC n).1) (fun n=>(PC n).1) D₀
  let V₀ := fun n=>U n∩Z
  let G₀ := fun n=>F₀ n∩F₀ k
  let G₁ := fun n=>P₀ n∩P₀ k
  let δ := fun n : ℕ=> e * actualS1WiderConePrice n
  have de (n : ℕ) : δ n≤e := by
    unfold δ actualS1WiderConePrice
    exact mul_le_of_le_one_right e0.le (div_le_one_of_le₀ (by have q : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg n; linarith only [q]) (by positivity))
  have d0 (n : ℕ) : 0<δ n := by unfold δ actualS1WiderConePrice; positivity
  have dl : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,actualS1WiderConePrice,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul e :
        Tendsto (fun n : ℕ=>e*(1/((n:ℝ)+1))) atTop (𝓝 (e*0)))
  have KT (x : M) (X : x∈K) : H.g x (V x) (V x)<0 := (VF x X).1
  by_contra bad
  have Bn (n : ℕ) : ∃ W : ActualS1WidenedFiniteUnitWord H V (δ n) K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) (V₀ n) ∧ W.curve 0∈G₀ n ∧ W.curve (W.t W.n)∈G₁ n := by
    by_contra h
    refine bad ⟨V₀ n,G₀ n,G₁ n,δ n,d0 n,de n,?_,?_,inter_subset_right,?_,?_,?_,?_,?_,?_⟩
    · exact (UC n).1.inter_right ZC.isClosed
    · rw [show interior (V₀ n)=interior (U n)∩interior Z from interior_inter]
      exact fun x X=>⟨(UC n).2.1 X,ΓZ X⟩
    · exact (FC n).1.inter_right (FC k).1.isClosed
    · exact (PC n).1.inter_right (PC k).1.isClosed
    · rw [show interior (G₀ n)=interior (F₀ n)∩interior (F₀ k) from interior_inter]
      exact fun x X=>⟨(FC n).2.1 X,(FC k).2.1 X⟩
    · rw [show interior (G₁ n)=interior (P₀ n)∩interior (P₀ k) from interior_inter]
      exact fun x X=>⟨(PC n).2.1 X,(PC k).2.1 X⟩
    · exact KD.mono inter_subset_right inter_subset_right
    · exact fun W WZ WF WP=>h ⟨W,WZ,WF,WP⟩
  choose W WZ Wf Wp using Bn
  let R₀ := max B 0
  have Wcap (n : ℕ) : (W n).t (W n).n≤R₀ := by
    let w := (W n).sameWordWiderAperture (d0 n).le (de n) KT
    exact ((cap w (fun _ x=>(WZ n x).2)).le : (W n).t (W n).n≤B).trans (le_max_left _ _)
  have inside (j : ℕ) : ∀ᶠ n in atTop,MapsTo (W n).curve (Icc (0:ℝ) ((W n).t (W n).n)) (U j) := by
    filter_upwards [eventually_ge_atTop j] with n N s S
    exact UM N (WZ n S).1
  have ends (j : ℕ) : ∀ᶠ n in atTop,(W n).curve 0∈F₀ j ∧ (W n).curve ((W n).t (W n).n)∈P₀ j := by
    filter_upwards [eventually_ge_atTop j] with n N
    exact ⟨FM N (Wf n).1,PM N (Wp n).1⟩
  obtain ⟨b,l,L,BF,BP⟩ := H.actualS1_same_bounded_wider_words_produce_actual_original_causal_band_bridge
    V VS K KC KT p room χ (fun i=>(SC i).1) supp full E R₀ (le_max_right _ _) δ (fun n=>(d0 n).le) dl W Wcap
    (F₀ k) (P₀ k) (FC k).1.isClosed (PC k).1.isClosed KD (fun n=>⟨(Wf n).2,(Wp n).2⟩)
    U F₀ P₀ (fun j=>(UC j).1.isClosed) (fun j=>(FC j).1.isClosed) (fun j=>(PC j).1.isClosed) inside ends
  rw [Feq] at BF
  rw [Peq] at BP
  rw [Ueq,inter_eq_right.mpr (ΓZ.trans (interior_subset.trans ZK))] at L
  exact no ⟨b,l,L,BF,BP⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_separation_persists_in_same_wider_compact_neighborhood
