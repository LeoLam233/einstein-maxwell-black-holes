import integration_tod3.RestActualOneEndKomarStokes

/-! A sequence of genuine outer radius shells tending to infinity.
Their widths are chosen only after continuity of the genuine flux
has been verified at each radius; no radial derivative estimate
is assumed. The shells can be disjoint so cutoff monotonicity does
not require uniform transition estimates. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_choose_ordered_outer_shells
    (R m : ℝ) (J : Ix3→SpaceModel→ℝ)
    (C : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R))
    (L : Tendsto (restActualExteriorAngularFlux J) atTop (𝓝 m)) :
    ∃ a b : ℕ→ℝ,Tendsto a atTop atTop ∧
      (∀ n,R<a n ∧ 0<a n ∧ a n<b n) ∧
      (∀ i j,i<j→ b i≤a j) ∧
      Tendsto (fun n=>restActualExteriorAngularAverage J (a n) (b n)) atTop (𝓝 m) := by
  let A := max R 0+1
  let a := fun n : ℕ=>A+2*(n:ℝ)
  have hA : R<A ∧ 0<A := ⟨lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one,
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one⟩
  have ar (n : ℕ) : R<a n := hA.1.trans_le (le_add_of_nonneg_right (by positivity))
  have a0 (n : ℕ) : 0<a n := hA.2.trans_le (le_add_of_nonneg_right (by positivity))
  have Ha : Tendsto a atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop r] with n h
    change r≤A+2*(n:ℝ)
    linarith only [h,hA.2,Nat.cast_nonneg (α:=ℝ) n]
  let δ := fun n : ℕ=>((n:ℝ)+2)⁻¹
  have δ0 (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  have e1 (k : ℕ) : δ k≤1 := by
    change ((k:ℝ)+2)⁻¹≤1
    rw [inv_eq_one_div,div_le_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+2),one_mul]
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have E (n : ℕ) : ∃ k : ℕ,dist (restActualExteriorAngularAverage J (a n) (a n+δ k))
      (restActualExteriorAngularFlux J (a n))<δ n :=
    ((rest_actual_exterior_angular_average_thin_limit R (a n) (ar n) (a0 n) J C).eventually
      (Metric.ball_mem_nhds _ (δ0 n))).exists
  choose k h using E
  let b := fun n=>a n+δ (k n)
  refine ⟨a,b,Ha,fun n=>⟨ar n,a0 n,lt_add_of_pos_right _ (δ0 _)⟩,?_,?_⟩
  · intro i j hij
    have H : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast hij
    change A+2*(i:ℝ)+δ (k i)≤A+2*(j:ℝ)
    linarith only [H,e1 (k i)]
  · have t : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro r
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop r] with n hn
      linarith
    have D : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp t
    apply Metric.tendsto_nhds.2
    intro ε ε0
    have ε' : 0<ε/2 := by positivity
    filter_upwards [D.eventually (Iio_mem_nhds ε'),(L.comp Ha).eventually (Metric.ball_mem_nhds m ε')]
      with n hn hm
    change δ n<ε/2 at hn
    change dist (restActualExteriorAngularFlux J (a n)) m<ε/2 at hm
    have T := dist_triangle (restActualExteriorAngularAverage J (a n) (b n))
      (restActualExteriorAngularFlux J (a n)) m
    change dist (restActualExteriorAngularAverage J (a n) (b n)) m<ε
    exact T.trans_lt (by linarith only [h n,hn,hm])

#print axioms rest_actual_choose_ordered_outer_shells
end
end EMClassification.Tod3.RestHarmonic
