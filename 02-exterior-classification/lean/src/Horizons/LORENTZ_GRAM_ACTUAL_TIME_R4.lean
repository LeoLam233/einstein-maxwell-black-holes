import TOD6_HORIZON_LORENTZ_GRAM_SEED_R6

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Varying bilinear metric, fixed reference Lorentz-orthonormal frame.
The nearby frame has the original values and converges in each
of its four slots. The ten Gram identities hold simultaneously. -/
theorem horizon_lorentz_four_frame_from_time
    {G : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X} (hG : HorizonFrameJointAt G x)
    (q₀ q₁ q₂ q₃ : E) (t : X → E) (ht : ContinuousAt t x) (ht0 : t x = q₀)
    (h₀ : G x q₀ q₀ = -1) (h₁ : G x q₁ q₁ = 1)
    (h₂ : G x q₂ q₂ = 1) (h₃ : G x q₃ q₃ = 1)
    (h01 : G x q₀ q₁ = 0) (h02 : G x q₀ q₂ = 0) (h03 : G x q₀ q₃ = 0)
    (h12 : G x q₁ q₂ = 0) (h13 : G x q₁ q₃ = 0) (h23 : G x q₂ q₃ = 0) :
    ∃ e₀ e₁ e₂ e₃ : X → E,
      (e₀ x = q₀ ∧ e₁ x = q₁ ∧ e₂ x = q₂ ∧ e₃ x = q₃) ∧
      (∀ y, e₀ y = horizonLorentzNormalize (horizonForgetBilinear (G y)) (t y)) ∧
      (ContinuousAt e₀ x ∧ ContinuousAt e₁ x ∧ ContinuousAt e₂ x ∧ ContinuousAt e₃ x) ∧
      ∀ᶠ y in 𝓝 x, G y (e₀ y) (e₀ y) = -1 ∧ G y (e₁ y) (e₁ y) = 1 ∧
        G y (e₂ y) (e₂ y) = 1 ∧ G y (e₃ y) (e₃ y) = 1 ∧
        G y (e₀ y) (e₁ y) = 0 ∧ G y (e₀ y) (e₂ y) = 0 ∧ G y (e₀ y) (e₃ y) = 0 ∧
        G y (e₁ y) (e₂ y) = 0 ∧ G y (e₁ y) (e₃ y) = 0 ∧ G y (e₂ y) (e₃ y) = 0 := by
  let L := fun y => horizonForgetBilinear (G y)
  let e₀ := fun y => horizonLorentzNormalize (L y) (t y)
  let r := fun (e v : X → E) y => horizonLorentzRemove (L y) (e y) (v y)
  let n := fun (v : X → E) y => horizonLorentzNormalize (L y) (v y)
  have hRem (e v : X → E) (a b : E)
      (he : ContinuousAt e x ∧ e x = a) (hv : ContinuousAt v x ∧ v x = b)
      (hne : G x a a ≠ 0) (ho : G x a b = 0) :
      ContinuousAt (r e v) x ∧ r e v x = b := by
    obtain ⟨hc,hEq⟩ := horizon_lorentz_remove_at_seed hG he.1 hv.1
      (by rw [he.2]; exact hne) (by rw [he.2,hv.2]; exact ho)
    exact ⟨hc,hEq.trans hv.2⟩
  have hNorm (v : X → E) (a : E) (hv : ContinuousAt v x ∧ v x = a)
      (hu : |G x a a| = 1) : ContinuousAt (n v) x ∧ n v x = a := by
    obtain ⟨hc,hEq⟩ := horizon_lorentz_normalize_at_seed hG hv.1
      (by rw [hv.2]; exact hu)
    exact ⟨hc,hEq.trans hv.2⟩
  have ne₀ : G x q₀ q₀ ≠ 0 := by rw [h₀]; norm_num
  have ne₁ : G x q₁ q₁ ≠ 0 := by rw [h₁]; norm_num
  have ne₂ : G x q₂ q₂ ≠ 0 := by rw [h₂]; norm_num
  have he₀ : ContinuousAt e₀ x ∧ e₀ x = q₀ :=
    hNorm t q₀ ⟨ht,ht0⟩ (by rw [h₀]; norm_num)
  let v₁ := r e₀ (fun _ => q₁)
  have hv₁ : ContinuousAt v₁ x ∧ v₁ x = q₁ :=
    hRem e₀ _ q₀ q₁ he₀ ⟨continuousAt_const,rfl⟩ ne₀ h01
  let e₁ := n v₁
  have he₁ : ContinuousAt e₁ x ∧ e₁ x = q₁ := hNorm v₁ _ hv₁ (by rw [h₁]; norm_num)
  let v₂ := r e₁ (r e₀ (fun _ => q₂))
  have hv₂ : ContinuousAt v₂ x ∧ v₂ x = q₂ :=
    hRem e₁ _ q₁ q₂ he₁ (hRem e₀ _ q₀ q₂ he₀ ⟨continuousAt_const,rfl⟩ ne₀ h02) ne₁ h12
  let e₂ := n v₂
  have he₂ : ContinuousAt e₂ x ∧ e₂ x = q₂ := hNorm v₂ _ hv₂ (by rw [h₂]; norm_num)
  let v₃ := r e₂ (r e₁ (r e₀ (fun _ => q₃)))
  have hv₃ : ContinuousAt v₃ x ∧ v₃ x = q₃ :=
    hRem e₂ _ q₂ q₃ he₂
      (hRem e₁ _ q₁ q₃ he₁ (hRem e₀ _ q₀ q₃ he₀ ⟨continuousAt_const,rfl⟩ ne₀ h03) ne₁ h13) ne₂ h23
  let e₃ := n v₃
  have he₃ : ContinuousAt e₃ x ∧ e₃ x = q₃ := hNorm v₃ _ hv₃ (by rw [h₃]; norm_num)
  refine ⟨e₀,e₁,e₂,e₃,⟨he₀.2,he₁.2,he₂.2,he₃.2⟩,(fun _ => rfl),⟨he₀.1,he₁.1,he₂.1,he₃.1⟩,?_⟩
  have hNeg : ∀ᶠ y in 𝓝 x, G y (t y) (t y) < 0 := by
    have hn : G x (t x) (t x) ∈ Iio (0:ℝ) := by
      change G x (t x) (t x) < 0
      rw [ht0,h₀]; norm_num
    exact (horizon_frame_pair_continuousAt hG ht ht).tendsto.eventually (isOpen_Iio.mem_nhds hn)
  have hPos (v : X → E) (a : E) (hv : ContinuousAt v x ∧ v x = a) (hp : G x a a = 1) :
      ∀ᶠ y in 𝓝 x, 0 < G y (v y) (v y) := by
    have hq : G x (v x) (v x) ∈ Ioi (0:ℝ) := by
      change 0 < G x (v x) (v x)
      rw [hv.2,hp]; norm_num
    exact (horizon_frame_pair_continuousAt hG hv.1 hv.1).tendsto.eventually (isOpen_Ioi.mem_nhds hq)
  filter_upwards [hNeg,hPos v₁ q₁ hv₁ h₁,hPos v₂ q₂ hv₂ h₂,hPos v₃ q₃ hv₃ h₃]
    with y hneg hp₁ hp₂ hp₃
  exact horizonLorentz_explicit_four_frame (L y) (t y) q₁ q₂ q₃ hneg hp₁ hp₂ hp₃

end
end EMClassification
#print axioms EMClassification.horizon_lorentz_four_frame_from_time

