import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_HEIGHT_GRAPH_CONTRADICTION
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_SLICE_ODE_REQUESTED_TIME_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_CONTINUE_COMPACT_TAIL_R3

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- If the actual lifted original slice is on the positive side, avoids
    the central forbidden ray and has compact finite terminal buffers,
    the infinite-affine branch cannot occur. Both local launch and local
    restart are supplied by its actual embedded height germs. -/
theorem horizon_infinite_branch_from_exact_slice_germs_and_compact_buffers
    (A : Set ((ℝ × B) × ℝ)) (e : B) (m C : ℝ)
    (hC : 0 < C) (hm : 0 ≤ m) {p : (ℝ × B) × ℝ} (hp : p ∈ A)
    (hpB : p.1.2 = m • e)
    (G : ∀ q ∈ A, HorizonActualSliceHeightGerm A q)
    (hPos : ∀ q ∈ A, 0 < q.2 ∧ q.1.2 ≠ 0)
    (hLower : ∀ q ∈ A, ∀ R : HorizonActualSliceHeightGerm A q,
      -C*q.2^2 ≤ (horizonGraphHeightVector e R.h q).2)
    (hBuffers : ∀ (V : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ)),
      (∀ q ∈ A, ∀ R : HorizonActualSliceHeightGerm A q,
        V q = horizonGraphHeightVector e R.h q) →
      ∀ {a b : ℝ}, a < p.1.1 → p.1.1 < b →
        ∀ f : ℝ → ((ℝ × B) × ℝ), f p.1.1 = p →
        MapsTo f (Ioo a b) A → (∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t) →
        ∃ a' ∈ Ico a b, ∃ K : Set ((ℝ × B) × ℝ), IsCompact K ∧ K ⊆ A ∧
          MapsTo f (Ioo a' b) K) :
    False := by
  obtain ⟨V,hV,hLocal⟩ := horizon_actual_affine_slice_vector_from_local_height_germs A e G
  obtain ⟨δ,hδ,f,hf,hIn,hD⟩ :=
    horizon_actual_affine_slice_ode_exists_in_same_slice A e V hV hp (G p hp)
  let t₀ := p.1.1
  let a := t₀-δ
  have ha : a < t₀ := by dsimp only [a]; linarith
  have he : t₀ < t₀+δ := by linarith
  have hRead (q : (ℝ × B) × ℝ) (hq : q ∈ A) :
      0 < q.2 ∧ q.1.2 ≠ 0 ∧ (V q).1.2 = (-q.2) • e ∧ -C*q.2^2 ≤ (V q).2 := by
    rw [hV q hq (G q hq)]
    exact ⟨(hPos q hq).1,(hPos q hq).2,rfl,hLower q hq (G q hq)⟩
  refine horizon_actual_infinite_height_graph_contradiction V A p hp e m C a t₀ ha hC hm
    hpB hLocal hRead ⟨t₀+δ,he,f,hf,hIn,hD⟩ ?_
  intro b hb g hg hgA hgD
  obtain ⟨a',ha',K,hK,hKA,hInK⟩ := hBuffers V hV ha hb g hg hgA hgD
  have hVK : ContinuousOn V K := by
    intro q hq
    obtain ⟨U,hU,W,hW,hEq⟩ := hLocal q (hKA hq)
    have hqU : q ∈ U := mem_of_mem_nhds hU
    change Tendsto V (𝓝[K] q) (𝓝 (V q))
    rw [←hEq ⟨hKA hq,hqU⟩]
    have hW' : Tendsto W (𝓝[K] q) (𝓝 (W q)) :=
      hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hW'.congr'
    have hhK : ∀ᶠ w in 𝓝[K] q, w ∈ K := self_mem_nhdsWithin
    have hhU : ∀ᶠ w in 𝓝[K] q, w ∈ U := nhdsWithin_le_nhds hU
    exact (hhK.and hhU).mono fun w hw => hEq ⟨hKA hw.1,hw.2⟩
  obtain ⟨c,hc,k,hEq,hkA,hkD⟩ := horizon_generator_actual_slice_ode_continue_at_finite_terminal_on_compact_tail
    ha'.1 ha'.2 K A hK hKA V hVK g hInK hgA hgD (fun q hq =>
      horizon_actual_affine_slice_ode_at_requested_time A e V hV (hKA hq) (G q (hKA hq)) b)
  exact ⟨c,hc,k,(hEq ⟨ha,hb⟩).trans hg,hkA,hkD⟩

end
end EMClassification
#print axioms EMClassification.horizon_infinite_branch_from_exact_slice_germs_and_compact_buffers