import TOD6_HORIZON_GENERATOR_FINITE_LIFT_LENGTH_LIMIT_R2
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- At an allegedly finite end of the same native arclength curve,
uniform speed and curvature force a limit of the actual position
and tangent together. The limit lies in the same closed phase
set; no arbitrary subsequence or branch change is made. -/
theorem other_end_actual_native_position_tangent_has_finite_phase_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) (K : Set (E × E)) (hK : IsClosed K)
    (f v acc : ℝ → E) (C : ℝ) (hC : 0 ≤ C)
    (hIn : ∀ t ∈ Ioo a b, (f t,v t) ∈ K)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t ∧ HasDerivAt v (acc t) t ∧
      ‖v t‖ ≤ C ∧ ‖acc t‖ ≤ C) :
    ∃ p ∈ K, Tendsto (fun t => (f t,v t)) (𝓝[Ioo a b] b) (𝓝 p) := by
  let I := Ioo a b
  let F := fun t : ℝ => (f t,v t)
  let _ : (𝓝[I] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo hab.ne]
    exact ⟨hab.le,le_rfl⟩
  have hJet (t : ℝ) (ht : t ∈ I) : HasDerivAt F (v t,acc t) t :=
    (hD t ht).1.prodMk (hD t ht).2.1
  have hBD (t : ℝ) (ht : t ∈ I) : ‖deriv F t‖ ≤ C := by
    rw [(hJet t ht).deriv,Prod.norm_def,max_le_iff]
    exact (hD t ht).2.2
  have hL (u v : I) : dist (F u) (F v) ≤ C * |(u:ℝ)-(v:ℝ)| := by
    rw [dist_eq_norm]
    have hMv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f:=F) (fun t ht => (hJet t ht).differentiableAt) hBD (convex_Ioo a b) v.2 u.2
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
  obtain ⟨q,hq⟩ := horizon_generator_lift_limit_from_length (fun u : I => F u) Subtype.val b hClock C hC hL
  have hq' : Tendsto F (𝓝[I] b) (𝓝 q) := by
    change map F (𝓝[I] b) ≤ 𝓝 q
    rw [←hlMap,Filter.map_map]
    exact hq
  have hMem : ∀ᶠ t in 𝓝[I] b, F t ∈ K := (show ∀ᶠ t in 𝓝[I] b, t ∈ I from self_mem_nhdsWithin).mono hIn
  exact ⟨q,hK.mem_of_tendsto hq' hMem,hq'⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_position_tangent_has_finite_phase_limit