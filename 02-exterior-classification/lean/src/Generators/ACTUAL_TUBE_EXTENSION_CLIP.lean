import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_AFFINE_TUBE_TAIL_ASSEMBLY

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def horizonTubeClip (R r : ℝ) (q : ℝ × (B × ℝ)) : ℝ × (B × ℝ) :=
  (q.1,((R / max R ‖q.2.1‖) • q.2.1,max (-r) (min r q.2.2)))

theorem horizon_tube_clip_continuous {R r : ℝ} (hR : 0 < R) :
    Continuous (horizonTubeClip (B:=B) R r) := by
  let b : ℝ × (B × ℝ) → B := Prod.fst ∘ Prod.snd
  let z : ℝ × (B × ℝ) → ℝ := Prod.snd ∘ Prod.snd
  have hb : Continuous b := continuous_fst.comp continuous_snd
  have hz : Continuous z := continuous_snd.comp continuous_snd
  exact continuous_fst.prodMk
    (((continuous_const.div (continuous_const.max hb.norm)
      (fun _ => (hR.trans_le (le_max_left _ _)).ne')).smul hb).prodMk
      (continuous_const.max (continuous_const.min hz)))

theorem horizon_tube_clip_mapsTo {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    MapsTo (horizonTubeClip (B:=B) R r) univ
      {q | ‖q.2.1‖ ≤ R ∧ q.2.2 ∈ Icc (-r) r} := by
  intro q _
  change ‖(R/max R ‖q.2.1‖) • q.2.1‖ ≤ R ∧
    max (-r) (min r q.2.2) ∈ Icc (-r) r
  refine ⟨?_,⟨le_max_left _ _,max_le (neg_le_self hr) (min_le_left _ _)⟩⟩
  have hM : 0 < max R ‖q.2.1‖ := hR.trans_le (le_max_left _ _)
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le hM.le)]
  calc
    _ ≤ (R/max R ‖q.2.1‖) * max R ‖q.2.1‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hR.le hM.le)
    _ = R := div_mul_cancel₀ _ hM.ne'

theorem horizon_tube_clip_eq_of_widths {R r : ℝ} (hR : 0 < R)
    (q : ℝ × (B × ℝ)) (h : ‖q.2.1‖ ≤ R ∧ q.2.2 ∈ Icc (-r) r) :
    horizonTubeClip R r q = q := by
  rcases q with ⟨s,b,z⟩
  unfold horizonTubeClip
  dsimp only [Prod.fst,Prod.snd] at h ⊢
  rw [max_eq_left h.1,div_self hR.ne',one_smul,min_eq_right h.2.2,max_eq_right h.2.1]

/-- A global continuity convenience for the partial-lift theorem.
The actual geodesic tube is never changed at the coordinates used
in the proof or at its possible terminal sheet point. -/
theorem horizon_tube_continuous_extension_within_widths
    {M : Type*} [TopologicalSpace M]
    (Ψ : ℝ × (B × ℝ) → M) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hΨ : ContinuousOn Ψ {q | ‖q.2.1‖ ≤ R ∧ q.2.2 ∈ Icc (-r) r}) :
    ∃ F : ℝ × (B × ℝ) → M, Continuous F ∧
      EqOn F Ψ {q | ‖q.2.1‖ ≤ R ∧ q.2.2 ∈ Icc (-r) r} := by
  refine ⟨Ψ ∘ horizonTubeClip R r,?_,?_⟩
  · exact continuousOn_univ.mp
      (hΨ.comp (horizon_tube_clip_continuous hR).continuousOn (horizon_tube_clip_mapsTo hR hr))
  · intro q hq
    exact congrArg Ψ (horizon_tube_clip_eq_of_widths hR q hq)

end
end EMClassification
#print axioms EMClassification.horizon_tube_continuous_extension_within_widths