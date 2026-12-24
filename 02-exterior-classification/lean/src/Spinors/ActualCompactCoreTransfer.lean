import integration_tod3.SpinActualCubeRellich

/-! Move the true strong cube subsequence from the smooth core to
a sequence in its H¹ graph closure. Only a vanishing approximation
price in the same strong L² metric is used. -/
namespace EMClassification.Tod3.SpinCompactness
open Filter Metric
open scoped Topology
noncomputable section

theorem actual_strong_subseq_of_vanishing_core_error {X : Type*} [PseudoMetricSpace X]
    (u v : ℕ→X) (j : ℕ→ℕ) (z : X) (jmono : StrictMono j)
    (err : Tendsto (fun n=>dist (u n) (v n)) atTop (𝓝 0))
    (lim : Tendsto (v ∘ j) atTop (𝓝 z)) :
    Tendsto (u ∘ j) atTop (𝓝 z) := by
  have es := err.comp jmono.tendsto_atTop
  rw [Metric.tendsto_atTop] at lim es ⊢
  intro ε ep
  let r := ε/2
  have rp : 0<r := by dsimp [r]; positivity
  obtain ⟨nv,hv⟩ := lim r rp
  obtain ⟨nu,hu⟩ := es r rp
  refine ⟨max nv nu,?_⟩
  intro n hn
  have a := hv n ((le_max_left _ _).trans hn)
  have b := hu n ((le_max_right _ _).trans hn)
  change dist (u (j n)) z<ε
  change dist (v (j n)) z<r at a
  change dist (dist (u (j n)) (v (j n))) 0<r at b
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at b
  have c := dist_triangle (u (j n)) (v (j n)) z
  dsimp [r] at a b
  linarith only [a,b,c]

#print axioms actual_strong_subseq_of_vanishing_core_error
end
end EMClassification.Tod3.SpinCompactness

