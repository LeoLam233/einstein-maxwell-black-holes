import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_R2

/-! Norm interpolation in the same Schauder ball: split the
actual physical slope differences at the scale t. Keeping
the powers of t explicit is essential for the next absorption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_rpow_interpolation_scale
    (t α : ℝ) (t₀ : 0<t) (t₁ : t≤1) (α₀ : 0≤α) :
    t^α≤1 ∧ t^α*t^(1-α)=t := by
  refine ⟨?_,?_⟩
  · simpa only [Real.one_rpow] using Real.rpow_le_rpow t₀.le t₁ α₀
  · rw [←Real.rpow_add t₀,show α+(1-α)=1 by ring,Real.rpow_one]

theorem actualGraph_classical_scalar_holder_from_increment
    (U : Set SpaceModel) (f : SpaceModel→ℝ) (t α M K : ℝ)
    (t₀ : 0<t) (t₁ : t≤1) (α₀ : 0<α) (α₁ : α≤1) (M₀ : 0≤M) (K₀ : 0≤K)
    (V : ∀ x∈U,|f x|≤2*M/t+3*K*t)
    (D : ∀ x∈U,∀ y∈U,|f x-f y|≤3*K*dist x y) :
    ActualGraphLocalScalarHolderBound U α (4*(M/(t*t^α))+6*(K*t^(1-α))) f := by
  obtain ⟨tp,tr⟩ := actualGraph_rpow_interpolation_scale t α t₀ t₁ α₀.le
  have p : 0<t^α := Real.rpow_pos_of_pos t₀ _
  have q : 0≤t^(1-α) := Real.rpow_nonneg t₀.le _
  let A := 4*(M/(t*t^α))+6*(K*t^(1-α))
  have A₀ : 0≤A := by dsimp only [A]; positivity
  have e : A*t^α=2*(2*M/t+3*K*t) := by
    dsimp only [A]
    have b : M/(t*t^α)*t^α=M/t := by field_simp
    rw [add_mul,show 4*(M/(t*t^α))*t^α=4*(M/(t*t^α)*t^α) by ring,b,
      show 6*(K*t^(1-α))*t^α=6*K*(t^α*t^(1-α)) by ring,tr]
    ring
  have T : 2*M/t+3*K*t≤A := by
    have g := mul_le_of_le_one_right A₀ tp
    rw [e] at g
    have P : 0≤2*M/t+3*K*t := by positivity
    linarith only [g,P]
  refine ⟨fun x hx=>(V x hx).trans T,?_⟩
  intro x hx y hy
  let d := dist x y
  have d₀ : 0≤d := dist_nonneg
  by_cases l : d≤t
  · by_cases n : d=0
    · have h : x=y := dist_eq_zero.mp n
      subst y
      simp only [sub_self,abs_zero]
      exact mul_nonneg A₀ (Real.rpow_nonneg (norm_nonneg _) _)
    · have dn : 0<d := lt_of_le_of_ne d₀ (Ne.symm n)
      have dr : d=d^α*d^(1-α) := by
        rw [←Real.rpow_add dn,show α+(1-α)=1 by ring,Real.rpow_one]
      have power : d^(1-α)≤t^(1-α) := Real.rpow_le_rpow d₀ l (sub_nonneg.mpr α₁)
      change |f x-f y|≤A*d^α
      calc
        _ ≤ 3*K*d := D x hx y hy
        _ = (3*K*d^(1-α))*d^α := by
          conv_lhs => rw [dr]
          ring
        _ ≤ (3*K*t^(1-α))*d^α := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left power (by positivity)) (Real.rpow_nonneg d₀ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          dsimp only [A]
          have g : 0≤M/(t*t^α) := div_nonneg M₀ (mul_nonneg t₀.le p.le)
          have h : 0≤K*t^(1-α) := mul_nonneg K₀ q
          linarith only [g,h]) (Real.rpow_nonneg d₀ _)
  · have power : t^α≤d^α := Real.rpow_le_rpow t₀.le (le_of_not_ge l) α₀.le
    change |f x-f y|≤A*d^α
    calc
      _ ≤ |f x|+|f y| := abs_sub _ _
      _ ≤ 2*M/t+3*K*t+(2*M/t+3*K*t) := add_le_add (V x hx) (V y hy)
      _ = A*t^α := by rw [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left power A₀

theorem actualGraph_classical_slope_full_holder_from_original_sup
    (z : SpaceModel) (r R t α M K : ℝ) (t₀ : 0<t) (t₁ : t≤1) (buf : r+t<R)
    (α₀ : 0<α) (α₁ : α≤1) (M₀ : 0≤M) (K₀ : 0≤K)
    (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ 2 u (ball z R))
    (U : ∀ x∈ball z R,|u x|≤M) (H : ∀ x∈ball z R,∀ i j,|graphCoreHessian u x i j|≤K) :
    ∀ j,ActualGraphLocalScalarHolderBound (closedBall z r) α
      (4*(M/(t*t^α))+6*(K*t^(1-α))) (graphDir (endUnitAxis j) u) := by
  intro j
  refine actualGraph_classical_scalar_holder_from_increment _ _ t α M K t₀ t₁ α₀ α₁ M₀ K₀
    (fun x hx=>actualGraph_slope_increment_price_from_original_sup z r R t M K t₀ buf u uC K₀ U H x hx j) ?_
  have le : closedBall z r⊆ball z R := closedBall_subset_ball (by linarith only [t₀,buf])
  intro x hx y hy
  rw [dist_eq_norm]
  exact actualGraph_classical_rows_on_convex_hessian_controls_slopes _ _ isOpen_ball Subset.rfl
    (convex_ball z R) u uC K K₀ H j x (le hx) y (le hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_rpow_interpolation_scale
#print axioms EMClassification.Tod4.actualGraph_classical_scalar_holder_from_increment
#print axioms EMClassification.Tod4.actualGraph_classical_slope_full_holder_from_original_sup
