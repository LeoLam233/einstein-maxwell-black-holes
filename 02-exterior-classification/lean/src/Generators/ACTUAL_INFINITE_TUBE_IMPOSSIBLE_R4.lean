import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_LAUNCH_SCREEN_UNIT
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_EXACT_GERMS_COMPACT_BUFFERS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_ORBIT_ORIGINAL_COMPACT_TAIL_R5
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_PARTIAL_ORBIT_BUFFER
import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_INTEGRAL_CLOCK_EXACT

open Set Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [FiniteDimensional ℝ B]

def horizonActualInfiniteAffineMap (κ : ℝ → ℝ) (q : ℝ × (B × ℝ)) :
    (ℝ × B) × ℝ :=
  ((horizonGeneratorAffineClock κ q.1,q.2.1),
     q.2.2/horizonGeneratorAffineFactor κ q.1)

def ClassificationInput.originalInfiniteAffineSlice
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (κ : ℝ → ℝ) (Ψ : ℝ × (B × ℝ) → M) (rb rr : ℝ) : Set ((ℝ × B) × ℝ) :=
  horizonActualInfiniteAffineMap κ '' {q | ‖q.2.1‖ < rb ∧ 0 < q.2.2 ∧ q.2.2 < rr ∧
    Ψ q ∈ Subtype.val '' H.actualExteriorSectionComponent x}

/-- Once the actual original tube and its genuinely embedded slice
    height charts have been produced, the infinite-affine branch is
    impossible. The local ODE, compact terminal continuation, signed
    screen control and finite contact are proved internally. -/
theorem ClassificationInput.original_actual_infinite_affine_tube_impossible
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (κ : ℝ → ℝ) (hκ : Continuous κ)
    (Ψ : ℝ × (B × ℝ) → M)
    (rb rr C : ℝ) (hrr : 0 < rr) (hC : 0 < C)
    (hΨ : ContinuousOn Ψ {q | ‖q.2.1‖ < rb ∧ 0 < q.2.2 ∧ q.2.2 < rr})
    (hClock : ∀ b : ℝ, ∃ s, b ≤ horizonGeneratorAffineClock κ s)
    (hIn : ∀ q : ℝ × (B × ℝ), ‖q.2.1‖ < rb → 0 < q.2.2 → q.2.2 < rr →
      Ψ q ∈ H.outside)
    (hAnn : ∀ q : ℝ × (B × ℝ), ‖q.2.1‖ < rb → q.2.2 ∈ Icc (rr/2) rr →
      Ψ q ∉ Subtype.val '' H.actualExteriorSectionComponent x)
    (hNo : ∀ q : ℝ × (B × ℝ), q.2.1 = 0 → 0 < q.2.2 → q.2.2 < rr →
      Ψ q ∉ Subtype.val '' H.actualExteriorSectionComponent x)
    (q₀ : ℝ × (B × ℝ)) (hq₀ : ‖q₀.2.1‖ < rb ∧ 0 < q₀.2.2 ∧ q₀.2.2 < rr ∧
      Ψ q₀ ∈ Subtype.val '' H.actualExteriorSectionComponent x)
    (G : ∀ z ∈ H.originalInfiniteAffineSlice x κ Ψ rb rr,
      HorizonActualSliceHeightGerm (H.originalInfiniteAffineSlice x κ Ψ rb rr) z)
    (hLower : ∀ z ∈ H.originalInfiniteAffineSlice x κ Ψ rb rr,
      ∀ R : HorizonActualSliceHeightGerm (H.originalInfiniteAffineSlice x κ Ψ rb rr) z,
      ∀ e : B, ‖e‖ = 1 → -C*z.2^2 ≤ (horizonGraphHeightVector e R.h z).2) :
    False := by
  let A := H.originalInfiniteAffineSlice x κ Ψ rb rr
  let F := horizonActualInfiniteAffineMap (B:=B) κ
  let Φ := horizonGeneratorAffineClock κ
  let P := horizonGeneratorAffineFactor κ
  let p := F q₀
  let m := ‖q₀.2.1‖
  have hp : p ∈ A := ⟨q₀,hq₀,rfl⟩
  have hm : 0 < m := norm_pos_iff.mpr (fun h => hNo q₀ h hq₀.2.1 hq₀.2.2.1 hq₀.2.2.2)
  obtain ⟨e,he,heq⟩ := horizon_actual_slice_launch_screen_unit q₀.2.1 hm
  have hPos (z : (ℝ × B) × ℝ) (hz : z ∈ A) : 0 < z.2 ∧ z.1.2 ≠ 0 := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact ⟨div_pos hq.2.1 (horizon_generator_affine_factor_positive κ q.1),
      fun hb => hNo q hb hq.2.1 hq.2.2.1 hq.2.2.2⟩
  refine horizon_infinite_branch_from_exact_slice_germs_and_compact_buffers A e m C hC hm.le hp heq
    G hPos (fun z hz R => hLower z hz R e he) ?_
  intro V hV a b ha hb f hf hF hD
  let t₀ := p.1.1
  let β := fun t => (f t).1.2
  let u := fun t => (f t).2
  let du := fun t => (V (f t)).2
  have hTime (t : ℝ) (ht : t ∈ Ioo a b) : (V (f t)).1.1 = 1 := by
    rw [hV (f t) (hF ht) (G _ (hF ht))]
    rfl
  have hClockRead := horizon_actual_slice_integral_clock_reads_exactly f (V ∘ f) ⟨ha,hb⟩
    (congrArg (fun q : (ℝ × B) × ℝ => q.1.1) hf) hD hTime
  have hud (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt u (du t) t ∧ HasDerivAt β ((-u t) • e) t := by
    have hv := congrArg (fun q : (ℝ × B) × ℝ => q.1.2) (hV (f t) (hF ht) (G _ (hF ht)))
    refine ⟨(hD t ht).snd, ?_⟩
    let P := (ContinuousLinearMap.snd ℝ ℝ B).comp
      (ContinuousLinearMap.fst ℝ (ℝ × B) ℝ)
    have hd : HasDerivAt β ((V (f t)).1.2) t :=
      P.hasFDerivAt.comp_hasDerivAt t (hD t ht)
    rwa [hv] at hd
  have hDu (t : ℝ) (ht : t ∈ Ioo a b) : -C*(u t)^2 ≤ du t := by
    change -C*(f t).2^2 ≤ (V (f t)).2
    rw [hV (f t) (hF ht) (G _ (hF ht))]
    exact hLower (f t) (hF ht) (G _ (hF ht)) e he
  have hDom : Ico t₀ b ⊆ Ioo a b := fun t ht => ⟨ha.trans_le ht.1,ht.2⟩
  have hbuf := horizon_actual_infinite_partial_orbit_screen_height_buffer u du β e he ⟨ha,hb⟩ C m hC.le hm
    ((congrArg (fun q : (ℝ × B) × ℝ => q.1.2) hf).trans heq)
    (fun t ht => (hPos (f t) (hF ht)).1) hud hDu
    (fun t ht => (hPos (f t) (hF ht)).2)
  let w := u t₀/(1+C*u t₀*(b-t₀))
  have hu₀ : 0 < u t₀ := (hPos (f t₀) (hF ⟨ha,hb⟩)).1
  have hw : 0 < w := by
    have ht := sub_nonneg.mpr hb.le
    dsimp only [w]
    positivity
  obtain ⟨z,hz⟩ := hClock b
  let hi := max q₀.1 z
  have hUpper : b ≤ Φ hi :=
    hz.trans ((horizon_generator_affine_clock_strict_mono κ hκ).monotone (le_max_right _ _))
  obtain ⟨K,hK,hFK,hKRead⟩ := H.actual_infinite_orbit_original_compact_tail x κ hκ Ψ
    q₀.1 hi rr m w t₀ b (le_max_left _ _) hrr hw (hΨ.mono (fun _ hq => ⟨hq.1.trans_lt hq₀.1,hq.2⟩)) rfl hUpper
    (fun q hq => hIn q (hq.trans_lt hq₀.1))
    (fun q hq => hAnn q (hq.trans_lt hq₀.1)) f
    (fun t ht => hClockRead t (hDom ht)) (fun t ht => (hbuf t ht).1)
    (fun t ht => (hbuf t ht).2) (fun t ht => by
      obtain ⟨q,hq,hRead⟩ := hF (hDom ht)
      exact ⟨q,hq.2.1,hq.2.2.1,hq.2.2.2,hRead.symm⟩)
  refine ⟨t₀,⟨ha.le,hb⟩,K,hK,?_, fun t ht => hFK ⟨ht.1.le,ht.2⟩⟩
  intro z hz
  obtain ⟨q,hq,hqr,hqr',hqS,hqEq⟩ := hKRead z hz
  exact ⟨q,⟨hq.trans_lt hq₀.1,hqr,hqr',hqS⟩,hqEq.symm⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_actual_infinite_affine_tube_impossible