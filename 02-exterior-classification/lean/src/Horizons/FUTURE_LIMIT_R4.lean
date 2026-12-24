import TOD6_HORIZON_LIMIT_ISOMETRY_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem horizon_return_slot_tendsto_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f : ℕ → X →L[ℝ] Y} {f₀ : X →L[ℝ] Y} {u : ℕ → X} {u₀ : X}
      (hf : Tendsto f atTop (𝓝 f₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
      Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ u₀)) := by
  have h : Continuous (fun z : (X →L[ℝ] Y) × X => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.continuousAt.tendsto.comp (hf.prodMk_nhds hu)

/-- Time orientation is closed at a strictly timelike limit.
Since the timelike norm is fixed below zero, no null or
zero limit can turn the nonpositive limiting orientation into zero. -/
theorem horizon_face_future_limit {a : ℝ} (ha : a < 0)
    (G : ℕ → E →L[ℝ] E →L[ℝ] ℝ) (G₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (v w : ℕ → E) (v₀ w₀ : E)
    (hG : Tendsto G atTop (𝓝 G₀)) (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hNorm : ∀ᶠ n in atTop, G n (v n) (v n) = a)
    (hOrient : ∀ᶠ n in atTop, G n (v n) (w n) < 0)
    (hNoZero : G₀ v₀ v₀ < 0 → G₀ v₀ w₀ ≠ 0) :
    G₀ v₀ v₀ = a ∧ G₀ v₀ w₀ < 0 := by
  have hV := horizon_return_slot_tendsto_apply (horizon_return_slot_tendsto_apply hG hv) hv
  have hW := horizon_return_slot_tendsto_apply (horizon_return_slot_tendsto_apply hG hv) hw
  have hV' : Tendsto (fun n => G n (v n) (v n)) atTop (𝓝 a) :=
    tendsto_const_nhds.congr' (hNorm.mono fun _ hn => hn.symm)
  have hEq := tendsto_nhds_unique hV hV'
  have hNonpos : G₀ v₀ w₀ ≤ 0 :=
    le_of_tendsto_of_tendsto hW tendsto_const_nhds (hOrient.mono fun _ h => h.le)
  exact ⟨hEq,lt_of_le_of_ne hNonpos (hNoZero (hEq.symm ▸ ha))⟩

end
end EMClassification
#print axioms EMClassification.horizon_face_future_limit
