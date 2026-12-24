import TOD4_TOD5_GRAPH_ACTUAL_DEGENERATE_COROTATING_GRAPH_FIRST_JETS_PAY_LAPSE_DECAY_ON_ALL_PHYSICAL_ANGULAR_LABELS_R4

open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the original scaled inverse metric the actual graph
pressure differs from its own clock pressure quadratically in
the same spatial conormal perturbation. No symmetry of the
written bilinear carrier needs to be re-established here. -/
theorem actualGraph_own_inverse_pair_bound_controls_the_same_graph_pressure
    (B : E→L[ℝ]E→L[ℝ]ℝ) (θ d : E) (K ε : ℝ)
    (K₀ : 0≤K) (BK : ∀ u v : E,|B u v|≤K*‖u‖*‖v‖) (θ₁ : ‖θ‖≤1) (dε : ‖d‖≤ε) :
    |(-B (θ-d) (θ-d))-(-B θ θ)|≤K*ε*(2+ε) := by
  have op (u v : E) (c d : ℝ) (hu : ‖u‖≤c) (hv : ‖v‖≤d) :
      |B u v|≤K*c*d := by
    have c₀ : 0≤c := (norm_nonneg _).trans hu
    exact (BK u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu K₀) hv
      (norm_nonneg _) (mul_nonneg K₀ c₀))
  have td : ‖θ-d‖≤1+ε := (norm_sub_le _ _).trans (add_le_add θ₁ dε)
  have R : (-B (θ-d) (θ-d))-(-B θ θ)=B d (θ-d)+B θ d := by
    have L : B (θ-d) (θ-d)=B θ θ-B θ d-B d (θ-d) := by
      simp only [map_sub,sub_apply]
      ring
    rw [L]
    ring
  rw [R]
  calc
    _≤ |B d (θ-d)|+|B θ d| := abs_add_le _ _
    _≤K*ε*(1+ε)+K*1*ε := add_le_add (op d (θ-d) ε (1+ε) dε td) (op θ d 1 ε θ₁ dε)
    _=K*ε*(2+ε) := by ring

/-- A fixed positive margin on the true scaled clock gives a
uniform pressure on the same graph for all sufficiently small
actual first jets. This retains the square root needed by the
true physical lapse instead of adding that as another input. -/
theorem actualGraph_small_true_conormal_with_pair_price_keeps_a_fixed_positive_own_pressure
    (K p : ℝ) (K₀ : 0<K) (p₀ : 0<p) :
    ∃ ε>0,∀ (B : E→L[ℝ]E→L[ℝ]ℝ) (θ d : E),
      (∀ u v : E,|B u v|≤K*‖u‖*‖v‖) → ‖θ‖≤1 → ‖d‖≤ε → p≤ -B θ θ →
      Real.sqrt (p/2)≤Real.sqrt (-B (θ-d) (θ-d)) := by
  let ε := min 1 (p/(6*K))
  have ε₀ : 0<ε := lt_min zero_lt_one (div_pos p₀ (by positivity))
  have ε₁ : ε≤1 := min_le_left _ _
  have εb : ε≤p/(6*K) := min_le_right _ _
  refine ⟨ε,ε₀,fun B θ d BK hθ hd P=>?_⟩
  have h := actualGraph_own_inverse_pair_bound_controls_the_same_graph_pressure
    B θ d K ε K₀.le BK hθ hd
  have S : K*ε*(2+ε)≤p/2 := by
    calc
      _≤K*ε*3 := mul_le_mul_of_nonneg_left (by linarith only [ε₁]) (mul_nonneg K₀.le ε₀.le)
      _=ε*(6*K)/2 := by ring
      _≤p/2 := div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity : 0<6*K)).mp εb) (by norm_num)
  exact Real.sqrt_le_sqrt (by linarith only [(abs_le.mp (h.trans S)).1,P])

/-- On every fixed-ratio degenerate annulus, an inverse-clock
error bounded by half the model margin already pays the
actual pressure required by the all-angle first-jet lapse
estimate. All constants are independent of the angular label. -/
theorem actualGraph_same_degenerate_pairwise_inverse_price_and_clock_pay_actual_normalizing_pressure
    (K Γmax R : ℝ) (K₀ : 0<K) (G₀ : 0<Γmax) (R₀ : 0<R) :
    let p := 1/(2*(Γmax*R^2))
    ∃ ε>0,∀ (B : E→L[ℝ]E→L[ℝ]ℝ) (θ d : E) (Γ y : ℝ),
      (∀ u v : E,|B u v|≤K*‖u‖*‖v‖) → ‖θ‖≤1 → ‖d‖≤ε → 0<Γ → Γ≤Γmax → 0<y → y≤R →
      |(-B θ θ)-1/(Γ*y^2)|≤p →
      Real.sqrt (p/2)≤Real.sqrt (-B (θ-d) (θ-d)) := by
  intro p
  have p₀ : 0<p := by dsimp [p]; positivity
  obtain ⟨ε,ε₀,C⟩ := actualGraph_small_true_conormal_with_pair_price_keeps_a_fixed_positive_own_pressure
    (E:=E) K p K₀ p₀
  refine ⟨ε,ε₀,fun B θ d Γ y BK hθ hd g₀ gM y₀ yR error=>C B θ d BK hθ hd ?_⟩
  have M : Γ*y^2≤Γmax*R^2 := mul_le_mul gM (pow_le_pow_left₀ y₀.le yR 2)
    (sq_nonneg _) G₀.le
  have n : 1/(Γmax*R^2)≤1/(Γ*y^2) := one_div_le_one_div_of_le (by positivity) M
  have two : 1/(Γmax*R^2)=2*p := by
    have h : Γmax*R^2≠0 := by positivity
    dsimp only [p]
    rw [mul_one_div]
    exact (div_eq_div_iff h (mul_ne_zero two_ne_zero h)).mpr (by ring)
  rw [two] at n
  linarith only [n,(abs_le.mp error).1]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_own_inverse_pair_bound_controls_the_same_graph_pressure
#print axioms EMClassification.Tod4.actualGraph_small_true_conormal_with_pair_price_keeps_a_fixed_positive_own_pressure
#print axioms EMClassification.Tod4.actualGraph_same_degenerate_pairwise_inverse_price_and_clock_pay_actual_normalizing_pressure
