import C30RSeat03CornerCutEstimate
import Mathlib.Topology.MetricSpace.Thickening

namespace EMClassification.Tod4
open Set Function Filter Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A compact set of real model jets fits into its own admissible open
pressure chamber. Comparison with any nearby actual jet is uniform in
the angular event and all fixed ratio refinements: only each short
straight segment needs to lie in the chamber, not the convex hull
of the entire physical model family. -/
theorem c30rTod5_one_true_compact_model_jet_set_pays_its_uniform_nearby_scalar_error_by_the_same_derivative
    (O K : Set E) (OO : IsOpen O) (KC : IsCompact K) (KO : K⊆O)
    (F : E→ℝ) (F₁ : ContDiffOn ℝ 1 F O) :
    ∃ d>0,∃ B≥0,∀ x∈K,∀ y : E,dist y x≤d →
      y∈O ∧ |F y-F x|≤B*dist y x := by
  obtain ⟨d,d₀,cover⟩ := KC.exists_cthickening_subset_open OO KO
  let C := cthickening d K
  have CC : IsCompact C := KC.cthickening
  have CO : C⊆O := cover
  have D := F₁.continuousOn_fderiv_of_isOpen OO (by norm_num)
  obtain ⟨M,hM⟩ := CC.exists_bound_of_continuousOn (D.mono CO)
  let B := max 0 M
  have B₀ : 0≤B := le_max_left _ _
  refine ⟨d,d₀,B,B₀,?_⟩
  intro x X y Y
  have CB : closedBall x d⊆C := fun z Z=>mem_cthickening_of_dist_le z x d K X Z
  have HY : y∈closedBall x d := Y
  have HX : x∈closedBall x d := mem_closedBall_self d₀.le
  have diff (z : E) (Z : z∈closedBall x d) : DifferentiableAt ℝ F z :=
    (F₁.contDiffAt (OO.mem_nhds (CO (CB Z)))).differentiableAt (by norm_num)
  have bd (z : E) (Z : z∈closedBall x d) : ‖fderiv ℝ F z‖≤B :=
    (hM z (CB Z)).trans (le_max_right _ _)
  have H := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le diff bd HX HY
  refine ⟨CO (CB HY),?_⟩
  simpa only [Real.norm_eq_abs,dist_eq_norm] using H

/-- The measured model margin \(c e^{1-p}\) wins over the actual
\(O(e)\) first-jet error, simultaneously for both comparison profiles.
The same pressure chamber is retained for the two actual profiles;
no uniform continuation through a null jet is an input. -/
theorem c30rTod5_the_same_actual_scaled_first_jet_error_is_smaller_than_both_degenerate_inner_barrier_curvature_margins
    {I : Type*} (O K : Set E) (OO : IsOpen O) (KC : IsCompact K) (KO : K⊆O)
    (F : E→ℝ) (F₁ : ContDiffOn ℝ 1 F O)
    (p c D : ℝ) (p₀ : 0<p) (p₁ : p<1) (c₀ : 0<c) (D₀ : 0≤D)
    (old new : Bool→ℝ→I→E)
    (spot : ∀ b e i,e∈Ioc (0:ℝ) 1 → old b e i∈K ∧ dist (new b e i) (old b e i)≤D*e)
    (minus : ∀ e i,e∈Ioc (0:ℝ) 1→F (old false e i)≤ -c*e^(1-p))
    (plus : ∀ e i,e∈Ioc (0:ℝ) 1→c*e^(1-p)≤F (old true e i)) :
    ∃ η>0,∀ e∈Ioo (0:ℝ) η,∀ i,
      new false e i∈O ∧ new true e i∈O ∧
      F (new false e i)≤ -(c/2)*e^(1-p) ∧
      (c/2)*e^(1-p)≤F (new true e i) := by
  obtain ⟨d,d₀,B,B₀,comp⟩ :=
    c30rTod5_one_true_compact_model_jet_set_pays_its_uniform_nearby_scalar_error_by_the_same_derivative O K OO KC KO F F₁
  let s := min 1 (d/(D+1))
  have s₀ : 0<s := lt_min zero_lt_one (div_pos d₀ (by positivity))
  let θ := c/(2*(B*D+1))
  have θ₀ : 0<θ := div_pos c₀ (by positivity)
  have q : ContinuousAt (fun e:ℝ=>e^p) 0 := Real.continuousAt_rpow_const _ _ (Or.inr p₀.le)
  have z : (0:ℝ)^p<θ := by rwa [Real.zero_rpow p₀.ne']
  obtain ⟨r,r₀,w⟩ := Metric.eventually_nhds_iff.mp (q.eventually (gt_mem_nhds z))
  refine ⟨min s r,lt_min s₀ r₀,?_⟩
  intro e E i
  have Es : e<s := (lt_min_iff.mp E.2).1
  have Er : dist e 0<r := by simpa only [Real.dist_eq,sub_zero,abs_of_pos E.1]
    using (lt_min_iff.mp E.2).2
  have E1 : e∈Ioc (0:ℝ) 1 := ⟨E.1,Es.le.trans (min_le_left _ _)⟩
  have Eb : D*e≤d := by
    have J : e≤d/(D+1) := Es.le.trans (min_le_right _ _)
    have J' := (le_div_iff₀ (by positivity : 0<D+1)).mp J
    nlinarith only [J',E.1]
  have all (b : Bool) : new b e i∈O ∧
      |F (new b e i)-F (old b e i)|≤B*(D*e) := by
    obtain ⟨K',N⟩ := spot b e i E1
    obtain ⟨m,A⟩ := comp (old b e i) K' (new b e i) (N.trans Eb)
    exact ⟨m,A.trans (mul_le_mul_of_nonneg_left N B₀)⟩
  have π : 0<e^(1-p) := Real.rpow_pos_of_pos E.1 _
  have mul : e^(1-p)*e^p=e := by
    rw [←Real.rpow_add E.1,show 1-p+p=1 by ring,Real.rpow_one]
  have k := (lt_div_iff₀ (by positivity : 0<2*(B*D+1))).mp (w Er)
  have k' := mul_lt_mul_of_pos_left k π
  rw [←mul_assoc,mul] at k'
  have EC : B*(D*e)≤c/2*e^(1-p) := by nlinarith only [k',E.1]
  obtain ⟨nf,Af⟩ := all false
  obtain ⟨nt,At⟩ := all true
  exact ⟨nf,nt,by linarith only [(abs_le.mp Af).2,EC,minus e i E1],
    by linarith only [(abs_le.mp At).1,EC,plus e i E1]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_compact_model_jet_set_pays_its_uniform_nearby_scalar_error_by_the_same_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_scaled_first_jet_error_is_smaller_than_both_degenerate_inner_barrier_curvature_margins