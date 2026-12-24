
import C30RSeatHorizontalContactPressure
import C30RTod5OneFixedTrueSmallFiniteRadiusAndRecedingCutsShareTheSameUniformRimTolerance

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

/-- The original L² weighting is exact at all admissible parameters,
including s=1 where the physical auxiliary lapse itself vanishes.
The same true sharp pressure gives the base lapse N_b, so the
coefficient passed along the continuation is exactly L²(m²−N²). -/
theorem c30rTod5_the_original_pressure_and_positive_L_give_the_same_weighted_contact_gap_and_base_lapse
    (s L P : ℝ) (hs : s∈Icc (0:ℝ) 1) (L₀ : 0<L) (P₀ : 0<P) :
    let N := c30rScaledPhysicalLapse s L P
    let m := c30rLocalMassRead s L
    let N_b := L^(1/3:ℝ)/Real.sqrt P
    L^2*(m^2-N^2)=(1+s)^4/4-(1-s^2)*N_b^2 ∧
    L^2*(m^2-N^2)=(1+s)^4/4-(1-s^2)*L^((2:ℝ)/3)/P := by
  intro N m Nb
  let a := Real.sqrt (1-s^2)
  let k := Real.sqrt P
  have kp : 0<k := Real.sqrt_pos.mpr P₀
  have k2 : k^2=P := Real.sq_sqrt P₀.le
  have a2 : a^2=1-s^2 := Real.sq_sqrt (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith only [hs.1])])
  have lm : L*m=(1+s)^2/2 := by
    change L*((1+s)^2/(2*L))=_
    field_simp [L₀.ne'] <;> ring
  have ln : L*N=a*Nb := by
    change L*(a*L^(1/3:ℝ)/(L*k))=a*(L^(1/3:ℝ)/k)
    field_simp [L₀.ne',kp.ne'] <;> ring
  have n2 : Nb^2=L^((2:ℝ)/3)/P := by
    change (L^(1/3:ℝ)/k)^2=L^((2:ℝ)/3)/P
    rw [div_pow,k2,pow_two,←Real.rpow_add L₀]
    norm_num
  have la : L^2*(m^2-N^2)=(1+s)^4/4-(1-s^2)*Nb^2 := by
    calc
      _=(L*m)^2-(L*N)^2 := by ring
      _=((1+s)^2/2)^2-a^2*Nb^2 := by rw [lm,ln,mul_pow]
      _=_ := by rw [a2];ring
  exact ⟨la,by rw [la,n2];ring⟩

/-- Exactly the C30R comparison sphere calculation, with the
single δ-uniform error allowance and no loss near the upper
endpoint. The outer sphere reads its real rest-frame value
(1+s)/2; the inner spheres read their actual small lapse. -/
theorem c30rTod5_the_actual_comparison_lapse_tolerances_pay_the_required_common_positive_rim_gap
    (δ s η N_b : ℝ) (δ₀ : 0<δ) (hs : s∈Icc δ 1) (η₀ : 0≤η)
    (small : 2*η+η^2<δ*(1+δ)^3/4)
    (endPrice : |N_b-(1+s)/2|≤η ∨ |N_b|≤η) :
    δ*(1+δ)^3/4<(1+s)^4/4-(1-s^2)*N_b^2 := by
  let b := δ*(1+δ)^3/2
  let v := (1+s)/2
  have s₀ : 0≤s := δ₀.le.trans hs.1
  have a : 0≤1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith)]
  have a₁ : 1-s^2≤1 := by linarith only [sq_nonneg s]
  have v₀ : 0≤v := by unfold v;linarith
  have v₁ : v≤1 := by unfold v;linarith only [hs.2]
  have model : b≤s*(1+s)^3/2 := by
    have base : 1+δ≤1+s := by linarith only [hs.1]
    have cub : (1+δ)^3≤(1+s)^3 :=
      pow_le_pow_left₀ (by positivity) base 3
    exact div_le_div_of_nonneg_right (mul_le_mul hs.1 cub (by positivity) s₀) (by norm_num)
  have Pmodel : (1+s)^4/4-(1-s^2)*v^2=s*(1+s)^3/2 := by unfold v;ring
  have hb : b/2=δ*(1+δ)^3/4 := by
    dsimp only [b]
    ring
  rw [←hb] at small ⊢
  rcases endPrice with outer|inner
  · have nb : |N_b|≤v+η := by
      calc
        _=|N_b-v+v| := by rw [sub_add_cancel]
        _≤|N_b-v|+|v| := abs_add_le _ _
        _≤_ := by rw [abs_of_nonneg v₀];linarith only [outer]
    have e : N_b^2≤v^2+(2*η+η^2) := by
      have el := pow_le_pow_left₀ (abs_nonneg N_b) nb 2
      rw [sq_abs] at el
      nlinarith only [el,mul_nonneg η₀ (sub_nonneg.mpr v₁)]
    have t := mul_le_mul_of_nonneg_left e a
    have k := mul_le_mul_of_nonneg_right a₁ (show 0≤2*η+η^2 by positivity)
    nlinarith only [Pmodel,model,t,k,small]
  · have e := pow_le_pow_left₀ (abs_nonneg N_b) inner 2
    rw [sq_abs] at e
    have k := mul_le_mul a₁ e (sq_nonneg N_b) (by norm_num : 0≤(1:ℝ))
    nlinarith only [Pmodel,model,k,small,mul_nonneg a (sq_nonneg v),η₀]


/-- The finite axes are taken at a fixed small true radius, while
the other model rungs recede. From the asymptotic comparison on
those same actual sample sequences one obtains one positive
weighted gap on every physical comparison rim of every sufficiently
late filling. The mass, stationary pressure, parameter and two
lapses are all the original reads of each single sample. -/
theorem c30rTod5_the_same_finite_and_receding_physical_comparisons_make_every_late_rim_gap_strictly_positive
    {I : Type*} [Finite I] (W : I→ℕ→Type*)
    (s L P : ∀ i n,W i n→ℝ) (outer : I→Bool)
    (δ η : ℝ) (δ₀ : 0<δ) (η₀ : 0≤η)
    (small : 2*η+η^2<δ*(1+δ)^3/4)
    (sp : ∀ i n (w : W i n),s i n w∈Icc δ 1)
    (lp : ∀ i n (w : W i n),0<L i n w)
    (pp : ∀ i n (w : W i n),0<P i n w)
    (b : I→ℝ) (reserve : ∀ i,b i<η) :
    let base (i : I) (n : ℕ) (w : W i n) := (L i n w)^(1/3:ℝ)/Real.sqrt (P i n w)
    let model (i : I) (n : ℕ) (w : W i n) := if outer i then (1+s i n w)/2 else 0
    (∀ i,∀ r : ℕ→ℕ,Tendsto r atTop atTop→∀ w : ∀ n,W i (r n),
      ∃ (j : ℕ→ℕ) (l m : ℝ),StrictMono j ∧ |l-m|≤b i ∧
        Tendsto (fun n=>base i (r (j n)) (w (j n))) atTop (𝓝 l) ∧
        Tendsto (fun n=>model i (r (j n)) (w (j n))) atTop (𝓝 m)) →
    ∃ n₀ : ℕ,∀ n≥n₀,∀ i,∀ w : W i n,
      let m := c30rLocalMassRead (s i n w) (L i n w)
      let N := c30rScaledPhysicalLapse (s i n w) (L i n w) (P i n w)
      δ*(1+δ)^3/4<(L i n w)^2*(m^2-N^2) ∧ 0<m^2-N^2 := by
  intro base model lim
  obtain ⟨n₀,close⟩ :=
    c30rTod5_the_true_fixed_finite_rims_and_moving_outer_and_degenerate_rims_keep_one_threshold
      W base model b η reserve lim
  refine ⟨n₀,?_⟩
  intro n nn i w m N
  let t := s i n w
  let D := L i n w
  let p := P i n w
  have price : |base i n w-(1+t)/2|≤η ∨ |base i n w|≤η := by
    have h := (close n nn i w).le
    by_cases o : outer i
    · exact Or.inl (by simpa [model,o,t] using h)
    · exact Or.inr (by simpa [model,o] using h)
  have con := c30rTod5_the_actual_comparison_lapse_tolerances_pay_the_required_common_positive_rim_gap
    δ t η (base i n w) δ₀ (sp i n w) η₀ small price
  have t₀ : t∈Icc (0:ℝ) 1 := ⟨δ₀.le.trans (sp i n w).1,(sp i n w).2⟩
  have read : D^2*(m^2-N^2)=(1+t)^4/4-(1-t^2)*(base i n w)^2 :=
    (c30rTod5_the_original_pressure_and_positive_L_give_the_same_weighted_contact_gap_and_base_lapse
      t D p t₀ (lp i n w) (pp i n w)).1
  have pos : δ*(1+δ)^3/4<D^2*(m^2-N^2) := read.symm ▸ con
  refine ⟨pos,?_⟩
  by_contra! e
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) e))
    ((show 0<δ*(1+δ)^3/4 by positivity).trans pos)

#print axioms c30rTod5_the_original_pressure_and_positive_L_give_the_same_weighted_contact_gap_and_base_lapse
#print axioms c30rTod5_the_actual_comparison_lapse_tolerances_pay_the_required_common_positive_rim_gap
#print axioms c30rTod5_the_same_finite_and_receding_physical_comparisons_make_every_late_rim_gap_strictly_positive
end
end EMClassification.Tod4
