import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_SLICE_AFFINE_COORDINATES
import TOD6_HORIZON_GENERATOR_AFFINE_CLOCK_INVERSE_RANGE

open Set Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- Pay the continuation buffer from the actual original slice preimage,
    the forbidden annulus and the analytic lower height and screen caps.
    The compact object lives in the precise affine coordinate space used
    by its integral curves. -/
theorem ClassificationInput.actual_infinite_orbit_original_compact_tail
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (κ : ℝ → ℝ) (hκ : Continuous κ)
    (Ψ : ℝ × (B × ℝ) → M)
    (lo hi rr m w t₀ b : ℝ) (hlo : lo ≤ hi) (hrr : 0 < rr) (hw : 0 < w)
    (hΨ : ContinuousOn Ψ {q | ‖q.2.1‖ ≤ m ∧ 0 < q.2.2 ∧ q.2.2 < rr})
    (hT₀ : horizonGeneratorAffineClock κ lo = t₀)
    (hT₁ : b ≤ horizonGeneratorAffineClock κ hi)
    (hIn : ∀ q : ℝ × (B × ℝ), ‖q.2.1‖ ≤ m → 0 < q.2.2 → q.2.2 < rr →
      Ψ q ∈ H.outside)
    (hAnn : ∀ q : ℝ × (B × ℝ), ‖q.2.1‖ ≤ m → q.2.2 ∈ Icc (rr/2) rr →
      Ψ q ∉ Subtype.val '' H.actualExteriorSectionComponent x)
    (f : ℝ → ((ℝ × B) × ℝ))
    (hClock : ∀ t ∈ Ico t₀ b, (f t).1.1 = t)
    (hβ : ∀ t ∈ Ico t₀ b, ‖(f t).1.2‖ ≤ m)
    (hU : ∀ t ∈ Ico t₀ b, w ≤ (f t).2)
    (hRead : ∀ t ∈ Ico t₀ b, ∃ q : ℝ × (B × ℝ), 0 < q.2.2 ∧ q.2.2 < rr ∧
      Ψ q ∈ Subtype.val '' H.actualExteriorSectionComponent x ∧
      f t = ((horizonGeneratorAffineClock κ q.1,q.2.1),
        q.2.2 / horizonGeneratorAffineFactor κ q.1)) :
    ∃ K : Set ((ℝ × B) × ℝ), IsCompact K ∧ MapsTo f (Ico t₀ b) K ∧
      ∀ z ∈ K, ∃ q : ℝ × (B × ℝ), ‖q.2.1‖ ≤ m ∧ 0 < q.2.2 ∧ q.2.2 < rr ∧
        Ψ q ∈ Subtype.val '' H.actualExteriorSectionComponent x ∧
        z = ((horizonGeneratorAffineClock κ q.1,q.2.1),
          q.2.2 / horizonGeneratorAffineFactor κ q.1) := by
  let Φ := horizonGeneratorAffineClock κ
  let P := horizonGeneratorAffineFactor κ
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun s =>
    (horizon_generator_affine_factor_derivative κ hκ s).continuousAt
  obtain ⟨s,hS,hPmin⟩ := isCompact_Icc.exists_isMinOn (show (Icc lo hi).Nonempty from ⟨lo,le_rfl,hlo⟩)
    hPc.continuousOn
  have hps : 0 < P s := horizon_generator_affine_factor_positive κ s
  let K := Icc lo hi ×ˢ (closedBall (0:B) m ×ˢ Icc (w*P s) (rr/2))
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hKin : MapsTo Ψ K H.outside := by
    rintro q ⟨_,hqb,hqr⟩
    apply hIn q
    · simpa only [mem_closedBall,dist_zero_right] using hqb
    · exact (mul_pos hw hps).trans_le hqr.1
    · exact hqr.2.trans_lt (half_lt_self hrr)
  have hKDom : K ⊆ {q : ℝ × (B × ℝ) | ‖q.2.1‖ ≤ m ∧ 0 < q.2.2 ∧ q.2.2 < rr} := by
    rintro q ⟨_,hqb,hqr⟩
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hqb,
      (mul_pos hw hps).trans_le hqr.1,hqr.2.trans_lt (half_lt_self hrr)⟩
  let F : ℝ × (B × ℝ) → ((ℝ × B) × ℝ) := fun q =>
    ((Φ q.1,q.2.1),q.2.2/P q.1)
  have hFc : Continuous F :=
    (((continuous_iff_continuousAt.mpr (fun s => (horizon_generator_affine_clock_derivative κ hκ s).continuousAt)).comp
      continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_snd).div (hPc.comp continuous_fst) (fun q =>
        (horizon_generator_affine_factor_positive κ q.1).ne'))
  let A := {q | q ∈ K ∧ Ψ q ∈ Subtype.val '' H.actualExteriorSectionComponent x}
  refine ⟨F '' A, (H.actual_tube_compact_slice_preimage x K hK Ψ (hΨ.mono hKDom) hKin).image hFc,?_,?_⟩
  · intro t ht
    obtain ⟨q,hq₀,hqR,hqS,hqEq⟩ := hRead t ht
    have hSq : Φ q.1 = t := (congrArg (fun z : (ℝ × B) × ℝ => z.1.1) hqEq).symm.trans (hClock t ht)
    have hStart : Φ lo = t₀ := hT₀
    have hMono := horizon_generator_affine_clock_strict_mono κ hκ
    have hqI : q.1 ∈ Icc lo hi := by
      constructor
      · by_contra! hl
        have he := hMono hl
        change Φ q.1 < Φ lo at he
        exact (not_lt_of_ge ht.1) (show t < t₀ from by simpa only [hSq,hStart] using he)
      · by_contra! hh
        have he := hMono hh
        change Φ hi < Φ q.1 at he
        exact (not_lt_of_ge ((ht.2.le).trans hT₁)) (show Φ hi < t from by simpa only [hSq] using he)
    have hqβ : ‖q.2.1‖ ≤ m := by
      have h := congrArg (fun z : (ℝ × B) × ℝ => z.1.2) hqEq
      change (f t).1.2 = q.2.1 at h
      exact h ▸ hβ t ht
    have hqA : q.2.2 < rr/2 := by
      by_contra! hh
      exact hAnn q hqβ ⟨hh,hqR.le⟩ hqS
    have hqL : w*P s ≤ q.2.2 := by
      have hPos : 0 < P q.1 := horizon_generator_affine_factor_positive κ q.1
      have hpp : w*P s ≤ w*P q.1 := mul_le_mul_of_nonneg_left (hPmin hqI) hw.le
      have hu := hU t ht
      rw [hqEq] at hu
      exact hpp.trans ((le_div_iff₀ hPos).mp hu)
    exact ⟨q,⟨⟨hqI,by simpa only [mem_closedBall,dist_zero_right] using hqβ,⟨hqL,hqA.le⟩⟩,hqS⟩,hqEq.symm⟩
  · rintro z ⟨q,hq,rfl⟩
    exact ⟨q,by simpa only [mem_closedBall,dist_zero_right] using hq.1.2.1,(mul_pos hw hps).trans_le hq.1.2.2.1,hq.1.2.2.2.trans_lt (half_lt_self hrr),hq.2,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_infinite_orbit_original_compact_tail