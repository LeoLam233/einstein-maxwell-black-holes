import TOD4_TOD5_GRAPH_ACTUAL_UNIFORM_COMPARISON_SPHERES_FROM_ALL_REAL_RECEDING_SAMPLES
import TOD4_TOD5_GRAPH_ACTUAL_NONDEGENERATE_REFLECTED_FACE_LAPSE_DECAYS_IN_OWN_BOOST_RADIUS_R3

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- In a finite-face annulus one fixes the small original
boost radius before pushing the actual filling cuts farther
out. The limiting lapse there is only uniformly small, not
identically zero. The strict reserve between the limiting
defect and the chosen comparison tolerance is sufficient. -/
theorem c30rTod5_every_receding_actual_sample_with_a_strict_limiting_rim_reserve_pays_the_uniform_fixed_comparison
    (W : ℕ→Type*) (N model : ∀ n,W n→ℝ) (b η : ℝ) (bη : b<η)
    (limits : ∀ (r : ℕ→ℕ),Tendsto r atTop atTop→∀ w : ∀ n,W (r n),
      ∃ (i : ℕ→ℕ) (l m : ℝ),StrictMono i ∧ |l-m|≤b ∧
        Tendsto (fun n=>N (r (i n)) (w (i n))) atTop (𝓝 l) ∧
        Tendsto (fun n=>model (r (i n)) (w (i n))) atTop (𝓝 m)) :
    ∀ᶠ n in atTop,∀ w : W n,|N n w-model n w|<η := by
  classical
  by_contra bad
  have fail (a : ℕ) : ∃ n≥a,∃ w : W n,η≤|N n w-model n w| := by
    by_contra! e
    exact bad (eventually_atTop.mpr ⟨a,e⟩)
  choose r rGe w Wbad using fail
  have rC : Tendsto r atTop atTop := tendsto_atTop_mono rGe tendsto_id
  obtain ⟨i,l,m,_,margin,L,M⟩ := limits r rC w
  have re : η≤|l-m| := ge_of_tendsto ((L.sub M).abs) (Eventually.of_forall (fun n=>Wbad (i n)))
  exact (not_lt_of_ge (re.trans margin)) bη

/-- Use one finite threshold for the retained true comparison
region, after fixing the finite-face radii. The witnesses can
be all possible actual graphs and angular labels of each filling;
there is no selection of one graph before obtaining the bounds. -/
theorem c30rTod5_the_true_fixed_finite_rims_and_moving_outer_and_degenerate_rims_keep_one_threshold
    {I : Type*} [Finite I] (W : I→ℕ→Type*) (N model : ∀ i n,W i n→ℝ)
    (b : I→ℝ) (η : ℝ) (sharp : ∀ i,b i<η)
    (lim : ∀ i,∀ (r : ℕ→ℕ),Tendsto r atTop atTop→∀ w : ∀ n,W i (r n),
      ∃ (j : ℕ→ℕ) (l m : ℝ),StrictMono j ∧ |l-m|≤b i ∧
        Tendsto (fun n=>N i (r (j n)) (w (j n))) atTop (𝓝 l) ∧
        Tendsto (fun n=>model i (r (j n)) (w (j n))) atTop (𝓝 m)) :
    ∃ n₀ : ℕ,∀ n≥n₀,∀ i,∀ w : W i n,|N i n w-model i n w|<η :=
  eventually_atTop.mp (Filter.eventually_all.mpr (fun i=>
    c30rTod5_every_receding_actual_sample_with_a_strict_limiting_rim_reserve_pays_the_uniform_fixed_comparison
      (W i) (N i) (model i) (b i) η (sharp i) (lim i)))

#print axioms c30rTod5_the_true_fixed_finite_rims_and_moving_outer_and_degenerate_rims_keep_one_threshold
end
end EMClassification.Tod4
