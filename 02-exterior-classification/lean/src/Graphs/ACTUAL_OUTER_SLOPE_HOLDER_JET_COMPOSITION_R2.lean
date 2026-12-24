import TOD4_GRAPH_ACTUAL_OUTER_SLOPE_SECANT_UNIFORM_MATRIX_R3

/-! Coefficients F_p(x,Du) and the fixed-horizontal derivative
chord are Hölder on one scaled chart using only a Hölder price
for the actual first jet. This estimate avoids differentiation
of the unknown gradient in the initial C² estimate. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_outer_slope_Holder_in_Euclidean_norm
    (U : Set SpaceModel) (p : SpaceModel→SpaceModel) (α C : ℝ)
    (H : ∀ i : Ix3,ActualGraphLocalScalarHolderBound U α C (fun x=>p x i))
    (x : SpaceModel) (X : x∈U) (y : SpaceModel) (Y : y∈U) :
    ‖p x-p y‖≤3*C*‖x-y‖^α := by
  have a (i : Ix3) : ‖endUnitAxis i‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
  have e := sum_smul_endUnitAxis (p x-p y)
  rw [←e]
  calc
    _ ≤ ∑ i : Ix3,‖(p x-p y) i • endUnitAxis i‖ := norm_sum_le _ _
    _ = ∑ i : Ix3,|p x i-p y i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul,a,mul_one,Real.norm_eq_abs]
      rfl
    _ ≤ ∑ _i : Ix3,C*‖x-y‖^α := Finset.sum_le_sum (fun i _=>(H i).2 x X y Y)
    _ = 3*C*‖x-y‖^α := by simp; ring

theorem actualGraph_outer_same_first_jet_pays_Holder_coefficient
    (U : Set SpaceModel) (p : SpaceModel→SpaceModel) (G : SpaceModel×SpaceModel→ℝ)
    (α C L M : ℝ) (C₀ : 0≤C) (L₀ : 0≤L) (M₀ : 0≤M)
    (H : ∀ i : Ix3,ActualGraphLocalScalarHolderBound U α C (fun x=>p x i))
    (room : ∀ x∈U,∀ y∈U,‖x-y‖≤2*‖x-y‖^α)
    (slot : ∀ t∈Icc (0:ℝ) 1,∀ x∈U,|G (x,t • p x)|≤M)
    (bind : ∀ t∈Icc (0:ℝ) 1,∀ x∈U,∀ y∈U,
      |G (x,t • p x)-G (y,t • p y)|≤L*(‖x-y‖+‖t • p x-t • p y‖))
    (t : ℝ) (T : t∈Icc (0:ℝ) 1) :
    ActualGraphLocalScalarHolderBound U α (M+L*(2+3*C)) (fun x=>G (x,t • p x)) := by
  refine ⟨fun x X=>(slot t T x X).trans ?_,?_⟩
  · have m : 0≤L*(2+3*C) := by positivity
    linarith only [m]
  · intro x X y Y
    change |G (x,t • p x)-G (y,t • p y)|≤(M+L*(2+3*C))*‖x-y‖^α
    have d : ‖t • p x-t • p y‖≤3*C*‖x-y‖^α := by
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg T.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) T.2).trans
        (actualGraph_same_outer_slope_Holder_in_Euclidean_norm U p α C H x X y Y)
    have h := add_le_add (room x X y Y) d
    calc
      _ ≤ L*(‖x-y‖+‖t • p x-t • p y‖) := bind t T x X y Y
      _ ≤ L*(2*‖x-y‖^α+3*C*‖x-y‖^α) := mul_le_mul_of_nonneg_left h L₀
      _ ≤ _ := by nlinarith only [mul_nonneg M₀ (Real.rpow_nonneg (norm_nonneg (x-y)) α)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_outer_slope_Holder_in_Euclidean_norm
#print axioms EMClassification.Tod4.actualGraph_outer_same_first_jet_pays_Holder_coefficient
