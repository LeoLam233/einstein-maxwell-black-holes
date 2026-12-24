import TOD6_HORIZON_GENERATOR_FINITE_LIFT_LENGTH_LIMIT_R2
import Mathlib.Analysis.Calculus.MeanValue

open Set Function Filter Metric
open scoped Topology
namespace EMClassification

/-- An integral orbit on the original closed slice preimage cannot lose
its lift at finite time while confined to a compact safe set. -/
theorem horizon_generator_compact_integral_curve_has_finite_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Set E) (hK : IsCompact K) (V : E → E) (hV : ContinuousOn V K)
    (f : ℝ → E) {a b : ℝ} (hab : a < b)
    (hIn : MapsTo f (Ioo a b) K)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (V (f t)) t) :
    ∃ q ∈ K, Tendsto f (𝓝[Ioo a b] b) (𝓝 q) := by
  let I := Ioo a b
  let _ : (𝓝[I] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le,le_rfl⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hV
  let R := max C 0
  have hD : ∀ t ∈ I, ‖deriv f t‖ ≤ R := by
    intro t ht
    rw [(hd t ht).deriv]
    exact (hC (f t) (hIn ht)).trans (le_max_left _ _)
  have hL (u v : I) : dist (f u) (f v) ≤ R * |(u:ℝ)-(v:ℝ)| := by
    rw [dist_eq_norm]
    have hMv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f:=f) (fun t ht => (hd t ht).differentiableAt) hD (convex_Ioo a b) v.2 u.2
    simpa only [Real.norm_eq_abs] using hMv
  let l : Filter I := comap (Subtype.val : I → ℝ) (𝓝[I] b)
  have hlMap : map (Subtype.val : I → ℝ) l = 𝓝[I] b := by
    dsimp [l]
    apply map_comap_of_mem
    rw [Subtype.range_coe]
    exact self_mem_nhdsWithin
  let _ : l.NeBot := by
    apply Filter.NeBot.of_map (m := (Subtype.val : I → ℝ))
    rw [hlMap]
    infer_instance
  have hClock : Tendsto (Subtype.val : I → ℝ) l (𝓝 b) := by
    change map (Subtype.val : I → ℝ) l ≤ 𝓝 b
    rw [hlMap]
    exact nhdsWithin_le_nhds
  obtain ⟨q,hq⟩ := horizon_generator_lift_limit_from_length (fun u : I => f u)
    Subtype.val b hClock R (le_max_right _ _) hL
  have hq' : Tendsto f (𝓝[I] b) (𝓝 q) := by
    change map f (𝓝[I] b) ≤ 𝓝 q
    rw [←hlMap,Filter.map_map]
    exact hq
  have hMem : ∀ᶠ t in 𝓝[I] b, f t ∈ K :=
    mem_of_superset (self_mem_nhdsWithin : I ∈ 𝓝[I] b) hIn
  exact ⟨q,hK.isClosed.mem_of_tendsto hq' hMem,hq'⟩

end EMClassification
#print axioms EMClassification.horizon_generator_compact_integral_curve_has_finite_limit