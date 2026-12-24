import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_SEGMENT_JOIN_R2
import TOD6_HORIZON_GENERATOR_LINEAR_TRANSPORT_UNIQUE

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizon_generator_linear_transport_unique_from_right
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (A : ℝ → F →L[ℝ] F) (c d : ℝ → F)
    (hA : ContinuousOn A (Icc a b))
    (hc : ∀ t ∈ Icc a b, HasDerivAt c (A t (c t)) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (A t (d t)) t)
    (hb : c b = d b) : EqOn c d (Icc a b) := by
  let R := fun t : ℝ => a+b-t
  let B := fun t : ℝ => -A (R t)
  have hR : MapsTo R (Icc a b) (Icc a b) := by
    intro t ht
    exact ⟨by dsimp only [R]; linarith [ht.2],by dsimp only [R]; linarith [ht.1]⟩
  have hRc : Continuous R := continuous_const.sub continuous_id
  have hR' (t : ℝ) : HasDerivAt R (-1) t := (hasDerivAt_id t).const_sub (a+b)
  have hB : ContinuousOn B (Icc a b) := (hA.comp hRc.continuousOn hR).neg
  have hD (u : ℝ → F) (hu : ∀ t ∈ Icc a b, HasDerivAt u (A t (u t)) t)
      (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (u ∘ R) (B t ((u ∘ R) t)) t := by
    have h := (hu (R t) (hR ht)).scomp t (hR' t)
    simpa only [B,neg_smul,one_smul,neg_apply,Function.comp_apply] using h
  have h0 : (c ∘ R) a = (d ∘ R) a := by
    change c (a+b-a) = d (a+b-a)
    rw [show a+b-a=b by ring,hb]
  intro t ht
  have he := horizon_generator_linear_transport_unique B (c ∘ R) (d ∘ R)
    hB (hD c hc) (hD d hd) h0 (hR ht)
  have hRR : R (R t) = t := by dsimp only [R]; ring
  simpa only [Function.comp_apply,hRR] using he

variable {ι E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite physical frame trajectories agree across all chart pieces
provided they agree once. Only the true chart read at the common
base curve needs to be injective. -/
theorem horizon_frame_unique_on_original_interval
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F →L[ℝ] F)
    (hLocal : ∀ t : ℝ, ∃ j, IsOpen (U j) ∧ t ∈ U j ∧ ContinuousOn (A j) (U j) ∧
      ∀ s ∈ U j, Injective (W j s))
    {a b t : ℝ} {c d : ℝ → E}
    (hc : ∀ s ∈ Icc a b, HorizonFrameAt U W (fun j r u => A j r u) c s)
    (hd : ∀ s ∈ Icc a b, HorizonFrameAt U W (fun j r => A j r) d s)
    (ht : t ∈ Icc a b) (he : c t = d t) :
    EqOn c d (Icc a b) := by
  have near (s : ℝ) (hs : s ∈ Icc a b) : ∀ᶠ r in 𝓝[Icc a b] s, c s = d s ↔ c r = d r := by
    obtain ⟨j,hj,hsj,hA,hInj⟩ := hLocal s
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp (hj.mem_nhds hsj)
    rw [Real.ball_eq_Ioo] at hSub
    have hsI : s ∈ Ioo (s-δ) (s+δ) := ⟨sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩
    have loc {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
        (hu' : u ∈ Ioo (s-δ) (s+δ)) (hv' : v ∈ Ioo (s-δ) (s+δ)) (huv : u ≤ v) :
        c u = d u ↔ c v = d v := by
      have hI : Icc u v ⊆ U j := fun _ ht' => hSub ⟨hu'.1.trans_le ht'.1,ht'.2.trans_lt hv'.2⟩
      have hK : Icc u v ⊆ Icc a b := fun _ ht' => ⟨hu.1.trans ht'.1,ht'.2.trans hv.2⟩
      let F₁ := fun r => W j r (c r)
      let F₂ := fun r => W j r (d r)
      have hD₁ (r) (hr : r ∈ Icc u v) : HasDerivAt F₁ (A j r (F₁ r)) r :=
        hc r (hK hr) j (hI hr)
      have hD₂ (r) (hr : r ∈ Icc u v) : HasDerivAt F₂ (A j r (F₂ r)) r :=
        hd r (hK hr) j (hI hr)
      constructor
      · intro h
        have he' := horizon_generator_linear_transport_unique (A j) F₁ F₂ (hA.mono hI)
          hD₁ hD₂ (congrArg (W j u) h) (right_mem_Icc.mpr huv)
        exact hInj v (hSub hv') he'
      · intro h
        have he' := horizon_generator_linear_transport_unique_from_right (A j) F₁ F₂
          (hA.mono hI) hD₁ hD₂ (congrArg (W j v) h) (left_mem_Icc.mpr huv)
        exact hInj u (hSub hu') he'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hsI)] with r hr hr'
    rcases le_total s r with hrs|hsr
    · exact loc hs hr hsI hr' hrs
    · exact (loc hr hs hr' hsI hsr).symm
  intro s hs
  exact (isPreconnected_Icc.induction₂ (fun u v => c u = d u ↔ c v = d v) near
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) ht hs).mp he

end
end EMClassification
#print axioms EMClassification.horizon_generator_linear_transport_unique_from_right
#print axioms EMClassification.horizon_frame_unique_on_original_interval
