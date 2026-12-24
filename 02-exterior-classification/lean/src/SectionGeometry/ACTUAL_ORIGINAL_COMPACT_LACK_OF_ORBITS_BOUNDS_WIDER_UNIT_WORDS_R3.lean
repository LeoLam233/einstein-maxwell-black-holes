import TOD4_S1_ACTUAL_WIDENED_FINITE_WORD_NATIVE_LENGTH_RECEIPT_R2
import TOD4_S1_ACTUAL_LONGER_WORDS_SAME_SUBSEQUENCE_PRESERVES_NATIVE_AE_JETS_R3
import TOD4_S1_ACTUAL_SAME_ALL_OBSERVED_WIDENINGS_TO_ORIGINAL_HALF_ORBIT_R2
import TOD4_S1_ACTUAL_FINITE_COMPACT_NATIVE_CLOCK_ROOM_CUTOFF_RESTRICTED_INDEX
import TOD4_S1_ACTUAL_SAME_OLD_CUT_NESTED_PHYSICAL_COMPACT_BUFFERS_R4

open Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualS1WiderConePrice (n : ℕ) : ℝ := 1/((n:ℝ)+1)

set_option maxHeartbeats 1800000 in
/-- Temporal-lemma compactness stage on the actual old cut: if it
has no unit phase half-orbit, in one genuine smaller compact
neighborhood and for one nonzero widened aperture all physical
regular future words have bounded auxiliary length. The proof
chooses the smooth observations before the contradiction sequence. -/
theorem ClassificationInput.actualS1_no_old_cut_normalized_orbit_bounds_same_wider_unit_words
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (K₀ K : Set M) (K₀c : IsCompact K₀) (Kc : IsCompact K) (KK : K₀⊆interior K)
    (VF : ∀ x∈K,FutureTimelike H.g H.timeDirection x (V x))
    (old : K₀⊆closure (range H.cut.inclusion))
    (notOrbit : ¬∃ c : ℝ→M×SpaceTimeModel,
      (∀ t≥0,(c t).1∈closure (range H.cut.inclusion)) ∧
      (∀ t≥0,H.OriginalNormalizedNullAt V c t) ∧
      (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase V K₀)) :
    ∃ Z : Set M,∃ ε>0,∃ B : ℝ,
      IsCompact Z ∧ K₀⊆interior Z ∧ Z⊆K ∧
      ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
        MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n<B := by
  classical
  let room₀ := fun p : K=>Classical.choice (H.actualS1_original_frozen_clock_room_at_same_event V p.val VS (VF p.val p.property))
  obtain ⟨N,χ,SC,full,EF⟩ :=
    Tod4.actualS1_original_compact_has_finite_native_observation_with_centers_inside K Kc
      (fun p=>(room₀ p).P) (fun p=>(room₀ p).Po) (fun p=>(room₀ p).pP) (fun p=>(room₀ p).Ps)
  let I := {p // p∈N}
  let p := fun i : I=>i.val.val
  let R : ∀ i : I,ActualS1OriginalFrozenClockRoom H V (p i) := fun i=>room₀ i.val
  let F := Tod4.actualS1FiniteCutoffObservation χ (fun i=>extChartAt STModel (p i))
  have support (i : I) : tsupport (χ i)⊆(R i).P := (SC i).2.2.1
  have src (i : I) : tsupport (χ i)⊆(extChartAt STModel (p i)).source := (support i).trans (R i).Ps
  have FS (q : M) : ContDiffOn ℝ ∞ (F∘(extChartAt STModel q).symm) (extChartAt STModel q).target := by
    apply contDiffOn_pi.mpr
    intro i
    exact Tod4.actualS1_ordinary_native_coordinates_read_smooth_cutoff_observation
      (p i) q (χ i) (SC i).1 (src i)
  have E : Topology.IsClosedEmbedding (F∘Subtype.val : K→_) := EF
  have Fc : ContinuousOn F K := continuousOn_iff_continuous_domRestrict.mpr E.isEmbedding.continuous
  have Fj : InjOn F K := by
    intro x X y Y eq
    exact congrArg Subtype.val (E.isEmbedding.injective (show F (⟨x,X⟩ : K).val=F (⟨y,Y⟩ : K).val from eq))
  obtain ⟨Z,ZM,ZK,Zeq,_⟩ := Tod4.actualS1_same_old_cut_has_nested_compact_native_observation_buffers
    K₀ K K₀c Kc KK F Fc Fj
  have e0 (n : ℕ) : 0<actualS1WiderConePrice n := by unfold actualS1WiderConePrice; positivity
  by_contra bad
  have Bad (n : ℕ) :
      ∃ W : ActualS1WidenedFiniteUnitWord H V (actualS1WiderConePrice n) K,
        (n:ℝ)≤W.t W.n ∧ MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) (Z n) := by
    by_contra D
    exact bad ⟨Z n,actualS1WiderConePrice n,e0 n,n,(ZK n).1,(ZK n).2.1,(ZK n).2.2,
      fun W Q=>lt_of_not_ge (fun h=>D ⟨W,h,Q⟩)⟩
  choose W length room using Bad
  let a := fun n=>(W n).curve
  let d := fun n=>(W n).t (W n).n
  have K1 : K₀⊆K := KK.trans interior_subset
  have KT (x : M) (X : x∈K) : H.g x (V x) (V x)<0 := (VF x X).1
  obtain ⟨Q,P⟩ := ActualS1WidenedFiniteUnitWord.same_physical_unit_word_observation_and_ae
    (H:=H) (V:=V) VS K Kc KT F FS
  have J (n : ℕ) : ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) (d n)→
      ActualS1WideUnitNativeJetAt H V (actualS1WiderConePrice n) (a n) s :=
    (P _ (W n)).2
  have inside (j : ℕ) : ∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) (d n),a n t∈Z j := by
    filter_upwards [eventually_ge_atTop j] with n N t T
    exact ZM N (room n T)
  obtain ⟨b,A,δ,BC,bK,AK,δ0,BL,AL,U,AJ⟩ :=
    H.actualS1_all_native_limits_from_same_longer_compact_physical_words V K Kc F E d length a
      (fun n=>(W n).inside) Q (fun n=>(P _ (W n)).1)
      Z (fun n=>(ZK n).1.isClosed) inside actualS1WiderConePrice tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n=>(e0 n).le) J
  have bk (s : ℝ) (S : 0≤s) : b s∈K₀ := by
    have H := (bK s S).2
    rwa [Zeq] at H
  apply notOrbit
  exact H.actualS1_original_compact_wider_observation_limit_produces_old_cut_orbit V VS p R χ
    (fun j=>(SC j).1) support K₀ K K₀c Kc K1 (fun x X=>KT x (K1 X))
    (fun x X=>full x (K1 X)) A b BC bk (fun s S=>old (bk s S)) AK Q δ δ0 BL
    (fun _=>Filter.Eventually.of_forall fun n=>(AL n).lipschitzOnWith) U AJ

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_no_old_cut_normalized_orbit_bounds_same_wider_unit_words

