import TOD4_GRAPH_ACTUAL_CHRISTOFFEL_JET_PRICES_R4
import TOD4_GRAPH_ACTUAL_OBSERVER_ORIGINAL_RESERVE_R5
import TOD4_GRAPH_ACTUAL_ANGLE_LAPLACE_GAIN_R2

/-! The observer's real covariant first jet in the actual chart.
This reads the same connection used in the angle Laplacian. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

local notation "D" => @normActualOrdinaryPartial SpaceTimeModel _ _

theorem actualGraph_observer_field_coordinate_differentiates
    (V : SpaceTimeModel→SpaceTimeModel) (x u : SpaceTimeModel)
    (hV : DifferentiableAt ℝ V x) (a : Ix4) :
    fderiv ℝ V x u a=D (fun y=>V y a) u x := by
  let P : SpaceTimeModel→L[ℝ]ℝ := axisRead a
  have hP : HasFDerivAt (fun y=>V y a) (P.comp (fderiv ℝ V x)) x :=
    P.hasFDerivAt.comp x hV.hasFDerivAt
  exact (congrArg (fun A : SpaceTimeModel→L[ℝ]ℝ=>A u) hP.fderiv).symm

theorem actualGraph_observer_covariant_first_price
    (G : Cov2) (V : SpaceTimeModel→SpaceTimeModel) (x u : SpaceTimeModel)
    (hV : DifferentiableAt ℝ V x) (A B C L : ℝ) (hA : 0≤A) (_hB : 0≤B) (hL : 0≤L)
    (hΓ : ∀ a i j,|christoffel G x a i j|≤A)
    (hValue : ∀ a,|V x a|≤B) (hDir : ∀ a,|u a|≤L)
    (hD : ∀ a,|D (fun y=>V y a) u x|≤C) :
    ∀ a,|normChartNabla G V x u a|≤C+16*A*L*B := by
  intro a
  have hΓV : |chartGamma G x u (V x) a|≤16*A*L*B := by
    rw [chartGamma_coord]
    have P (i j : Ix4) : |christoffel G x a i j*u i*V x j|≤A*L*B := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (hΓ a i j) (hDir i) (abs_nonneg _) hA)
        (hValue j) (abs_nonneg _) (mul_nonneg hA hL)
    calc
      _ ≤ ∑ i : Ix4,|∑ j : Ix4,christoffel G x a i j*u i*V x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Ix4,∑ j : Ix4,|christoffel G x a i j*u i*V x j| :=
        Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Ix4,∑ _j : Ix4,(A*L*B) :=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>P i j))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  change |fderiv ℝ V x u a+chartGamma G x u (V x) a|≤_
  rw [actualGraph_observer_field_coordinate_differentiates V x u hV a]
  exact (abs_add_le _ _).trans (add_le_add (hD a) hΓV)

theorem actualGraph_observer_pull_first_same_ambient
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (x u : SpaceModel) (hj : DifferentiableAt ℝ j x) (hV : DifferentiableAt ℝ V (j x)) :
    normCutPullNabla G j (V ∘ j) x u=normChartNabla G V (j x) (fderiv ℝ j x u) := by
  have h := (hV.hasFDerivAt.comp x hj.hasFDerivAt).fderiv
  unfold normCutPullNabla normChartNabla
  rw [h]
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_observer_field_coordinate_differentiates
#print axioms EMClassification.Tod4.actualGraph_observer_covariant_first_price
#print axioms EMClassification.Tod4.actualGraph_observer_pull_first_same_ambient
