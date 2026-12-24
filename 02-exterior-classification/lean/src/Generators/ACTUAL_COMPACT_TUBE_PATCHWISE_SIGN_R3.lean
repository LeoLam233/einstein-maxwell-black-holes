import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_TUBE_TWO_SIDES_FROM_GERMS_R2

open Set Filter Metric
open scoped Topology
namespace EMClassification

/-- Only local physical graph-defining functions are required. The uniform
signed tube is computed in the original exterior and does not choose a
global chart or global defining function on the compact set of frames. -/
theorem horizon_actual_compact_tube_patchwise_sign
    {M P : Type*} [TopologicalSpace M] [TopologicalSpace P] [CompactSpace P]
    (Ψ : ℝ × P → M) (D : Set M)
    (hPatch : ∀ p : P, ∃ f d : ℝ × P → ℝ,
      (∀ᶠ q in 𝓝 ((0:ℝ),p),
        (Ψ q ∈ D ↔ f q < 0) ∧
        HasDerivAt (fun t => f (t,q.2)) (d q) q.1 ∧ d q < 0) ∧
      ∀ᶠ z in 𝓝 p, f (0,z) = 0) :
    ∃ ε > (0:ℝ), ∀ p r, |r| < ε → (Ψ (r,p) ∈ D ↔ 0 < r) := by
  let U : Set (ℝ × P) := {q | Ψ q ∈ D ↔ 0 < q.1}
  have hU (p : P) : ((0:ℝ),p) ∈ interior U := by
    obtain ⟨f,d,hLocal,hZero⟩ := hPatch p
    rw [mem_interior_iff_mem_nhds, nhds_prod_eq]
    rw [nhds_prod_eq] at hLocal
    obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hLocal
    obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhds_iff.mp hA
    refine Filter.mem_prod_iff.mpr ⟨ball 0 δ, ball_mem_nhds 0 hδ,
      B ∩ {z | f (0,z) = 0}, inter_mem hB hZero, ?_⟩
    rintro ⟨r,z⟩ ⟨hr,hz,hzero⟩
    change f (0,z) = 0 at hzero
    have hReal : ∀ t : ℝ, |t| < δ →
        (Ψ (t,z) ∈ D ↔ f (t,z) < 0) ∧
        HasDerivAt (fun t => f (t,z)) (d (t,z)) t ∧ d (t,z) < 0 := by
      intro t ht
      exact hAB ⟨hδA (by simpa [Real.dist_eq] using ht), hz⟩
    have hr' : |r| < δ := by simpa [Real.dist_eq] using hr
    have hI (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
        HasDerivAt (fun t => f (t,z)) (d (t,z)) t ∧ d (t,z) < 0 :=
      (hReal t (abs_lt.mpr ht)).2
    have hAnti : StrictAntiOn (fun t => f (t,z)) (Ioo (-δ) δ) :=
      strictAntiOn_of_deriv_neg (convex_Ioo ..)
        (fun t ht => (hI t ht).1.continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          rw [(hI t ht).1.deriv]
          exact (hI t ht).2)
    have hR : r ∈ Ioo (-δ) δ := abs_lt.mp hr'
    have h0 : (0:ℝ) ∈ Ioo (-δ) δ := abs_lt.mp (by simpa using hδ)
    change Ψ (r,z) ∈ D ↔ 0 < r
    rw [(hReal r hr').1]
    rcases lt_trichotomy r 0 with h|rfl|h
    · have H := hAnti hR h0 h
      change f (0,z) < f (r,z) at H
      rw [hzero] at H
      exact iff_of_false (not_lt_of_ge H.le) h.not_gt
    · rw [hzero]
    · have H := hAnti h0 hR h
      change f (r,z) < f (0,z) at H
      rw [hzero] at H
      exact iff_of_true H h
  obtain ⟨ε,hε,hεU⟩ := horizon_generator_compact_frame_common_open_radius
    (interior U) isOpen_interior hU
  exact ⟨ε,hε,fun p r hr => (show (r,p) ∈ U from interior_subset (hεU r (by simpa only [Real.norm_eq_abs] using hr) p))⟩

end EMClassification
#print axioms EMClassification.horizon_actual_compact_tube_patchwise_sign
