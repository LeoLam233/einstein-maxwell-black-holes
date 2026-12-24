import TOD4_TOD5_S1_ACTUAL_TRUE_INWARD_MOLLIFIER_RETAINS_A_QUARTER_OF_THE_STRICT_MARGIN_ON_THE_MOVED_PHYSICAL_CONE

namespace EMClassification.Tod4
noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

/-- The moved input of the conormal argument can move in the transverse
direction as well as the first clock. In the same native written metric
and observer, ordinary Lipschitz bounds pay both the squared-cone price
and the strict signed cross-pairing price. -/
theorem actualS1_same_native_metric_and_observer_lipschitz_bounds_pay_the_shifted_unit_cone_and_its_future_sign
    (O : Set X) (g : X→E→L[ℝ]E→L[ℝ]ℝ) (W : X→E)
    {C Cw : NNReal} (gLip : LipschitzOnWith C g O) (wLip : LipschitzOnWith Cw W O)
    {x y : X} (X₀ : x∈O) (Y₀ : y∈O) (v : E) (unit : ‖v‖=1)
    (B G η : ℝ) (wB : ‖W x‖≤B) (gB : ‖g y‖≤G)
    (_η0 : 0<η) (small : ((C:ℝ)*B+G*(Cw:ℝ))*dist x y≤η)
    (cone : g y v v≤0) (fut : g y v (W y)≤-2*η) :
    g x v v≤(C:ℝ)*dist x y ∧ g x v (W x)≤-η := by
  let d := dist x y
  let D := g x-g y
  have gD : ‖D‖≤(C:ℝ)*d := by
    exact (le_of_eq (dist_eq_norm (g x) (g y)).symm).trans (gLip.dist_le_mul x X₀ y Y₀)
  have WD : ‖W x-W y‖≤(Cw:ℝ)*d := by
    rw [←dist_eq_norm]
    exact wLip.dist_le_mul x X₀ y Y₀
  have normPair (K : E→L[ℝ]E→L[ℝ]ℝ) (u : E) : ‖K v u‖≤‖K‖*‖u‖ := by
    have q := ((K v).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (K.le_opNorm v) (norm_nonneg _))
    rwa [unit,mul_one] at q
  have C₀ : g x v v-g y v v≤(C:ℝ)*d := by
    have N := normPair D v
    rw [unit,mul_one] at N
    simp only [D,_root_.sub_apply,Real.norm_eq_abs] at N
    exact (le_abs_self _).trans (N.trans gD)
  have split : g x v (W x)-g y v (W y)=D v (W x)+g y v (W x-W y) := by
    dsimp only [D]
    rw [map_sub]
    simp only [_root_.sub_apply]
    ring
  have A₁ : D v (W x)≤((C:ℝ)*d)*B :=
    (le_abs_self _).trans ((normPair D (W x)).trans
      (mul_le_mul gD wB (norm_nonneg _) (mul_nonneg C.property (dist_nonneg))))
  have G0 : 0≤G := (norm_nonneg (g y)).trans gB
  have A₂ : g y v (W x-W y)≤G*((Cw:ℝ)*d) :=
    (le_abs_self _).trans ((normPair (g y) (W x-W y)).trans
      (mul_le_mul gB WD (norm_nonneg _) G0))
  have E : g x v (W x)-g y v (W y)≤((C:ℝ)*B+G*(Cw:ℝ))*d := by
    rw [split]
    calc
      _≤((C:ℝ)*d)*B+G*((Cw:ℝ)*d) := add_le_add A₁ A₂
      _=_ := by ring
  have P := E.trans small
  exact ⟨by linarith only [C₀,cone],by linarith only [P,fut]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_metric_and_observer_lipschitz_bounds_pay_the_shifted_unit_cone_and_its_future_sign
