import C30RSeatEndsInEveryTruePositiveRescaledEndRoomTheSameOriginalHodgeMarkAndGenuineStationaryVelocityReadBothLiteralMaxwellCorrectedKomarTensorsOnAllAngularAndNormalColumnsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem originalKomarFourTermDerivative (A : Ix4 → SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) (i : Ix4)
    (hA : ∀ a, DifferentiableAt ℝ (A a) x) :
    chartPartial (fun y => ∑ a : Ix4, A a y) x i =
      ∑ a : Ix4, chartPartial (A a) x i := by
  unfold chartPartial
  simpa only [_root_.sum_apply] using congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D (eAxis i))
    (fderiv_fun_sum (u:=(Finset.univ : Finset Ix4)) (fun a _ => hA a))


private theorem originalKomarOneWritten (G:Cov2)(V:E→E)(x:E)(j:Ix4):
 writtenKillingOne G V x j=∑k:Ix4,G x k j*V x k:=by
 unfold writtenKillingOne
 rw [chartB_eval];simp [eAxis]

/-- This identity uses the derivative of the actual lowered form, not a
separately controlled twist function. It therefore continues to hold at
ergosurfaces and for either native normalization of the clock. -/
theorem the_actual_lowered_stationary_covector_differentiates_to_its_finite_original_Komar_one_jet_polynomial_in_the_rescaled_four_dimensional_room
 (G:Cov2)(V:E→E)(x:E)
 (dg:∀k j:Ix4,DifferentiableAt ℝ (fun w=>G w k j) x)
 (dv:∀k:Ix4,DifferentiableAt ℝ (fun w=>V w k) x)(i j:Ix4):
 writtenKillingTwo G V x i j=
   (∑k:Ix4,(chartPartial (fun w=>G w k j) x i*V x k + G x k j * chartPartial (fun w=>V w k) x i))-
   (∑k:Ix4,(chartPartial (fun w=>G w k i) x j*V x k + G x k i * chartPartial (fun w=>V w k) x j)):=by
 have row(a b:Ix4):
    chartPartial (fun w=>writtenKillingOne G V w b) x a=
       ∑k:Ix4,(chartPartial (fun w=>G w k b) x a*V x k + G x k b*chartPartial (fun w=>V w k) x a):=by
   simp_rw [originalKomarOneWritten]
   rw [originalKomarFourTermDerivative (fun k w=>G w k b*V w k) x a (fun k=>(dg k b).mul (dv k))]
   apply Finset.sum_congr rfl
   intro k _
   rw [chartPartial_product (fun w=>G w k b) (fun w=>V w k) x a (dg k b) (dv k)]
 unfold writtenKillingTwo dOne
 rw [row,row]

theorem an_actual_uniform_bound_on_the_same_metric_and_velocity_one_jets_pays_each_unmodified_Komar_entry_without_an_inverse_metric
 (G:Cov2)(V:E→E)(x:E)(B:ℝ)(bp:0≤B)
 (dg:∀k j:Ix4,DifferentiableAt ℝ (fun w=>G w k j) x)
 (dv:∀k:Ix4,DifferentiableAt ℝ (fun w=>V w k) x)
 (values:∀k j:Ix4,|G x k j|≤B ∧ |V x k|≤B)
 (jets:∀a k j:Ix4,|chartPartial (fun w=>G w k j) x a|≤B ∧ |chartPartial (fun w=>V w k) x a|≤B):
 ∀i j,|writtenKillingTwo G V x i j|≤16*B^2:=by
 intro i j
 rw [the_actual_lowered_stationary_covector_differentiates_to_its_finite_original_Komar_one_jet_polynomial_in_the_rescaled_four_dimensional_room G V x dg dv i j]
 have row(a b:Ix4):|(∑k:Ix4,(chartPartial (fun w=>G w k b) x a*V x k+G x k b*chartPartial (fun w=>V w k) x a))|≤8*B^2:=by
   calc
    _ ≤∑k:Ix4,|chartPartial (fun w=>G w k b) x a*V x k+G x k b*chartPartial (fun w=>V w k) x a|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤∑_:Ix4,(B*B+B*B):=by
      apply Finset.sum_le_sum;intro k _
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (jets a k b).1 (values k b).2 (abs_nonneg _) bp) (mul_le_mul (values k b).1 (jets a k b).2 (abs_nonneg _) bp)
    _=8*B^2:=by simp;ring
 have sub(x y:ℝ):|x-y|≤|x|+|y|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
 exact (sub _ _).trans ((add_le_add (row i j) (row j i)).trans_eq (by ring))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_lowered_stationary_covector_differentiates_to_its_finite_original_Komar_one_jet_polynomial_in_the_rescaled_four_dimensional_room
#print axioms EMClassification.C30RSeatEnds.an_actual_uniform_bound_on_the_same_metric_and_velocity_one_jets_pays_each_unmodified_Komar_entry_without_an_inverse_metric
