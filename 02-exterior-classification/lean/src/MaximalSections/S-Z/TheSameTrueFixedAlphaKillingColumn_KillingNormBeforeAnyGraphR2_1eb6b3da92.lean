import C30RTod5TheAlreadySelectedExtremeAngularReaderPaysItsActualFixedAlphaLorentzAndCompleteMetricBudgetForAllCanonicalParametersBeforeAnyCompactFilling

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- The true Killing norm is evaluated in the same four-dimensional
fixed-alpha writer at the old endpoint of the canonical metric family.
The component and differential estimates already paid by this writer
give an original physical f bound before selecting any solution. -/
theorem c30rTod5_the_old_endpoint_of_one_genuine_fixed_alpha_metric_room_bounds_its_own_original_Killing_norm_by_its_measured_four_columns
  (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(z V:E)(B C:ℝ)
  (B0:0≤B)(C0:0≤C)(T:mfderiv NativeSpaceTimeModel STModel X z V=H.T (X z))
  (row:∀i j:Ix4,|(restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1) z) i j|≤B)
  (leg:‖V‖≤C):
  |c30rOriginalF H (X z)|≤16*B*C ^ 2:=by
  let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1)
  have real:chartB G z V V=H.g (X z) (H.T (X z)) (H.T (X z)):=by
    have m:=c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent
      X (c30rGlobalSharpTensor Qe 1) z V V
    change chartB G z V V=_ at m
    rw [T,c30rSharpIdentityAtOriginalParameter] at m
    exact m
  change |-H.g (X z) (H.T (X z)) (H.T (X z))|≤_
  rw [abs_neg,←real,chartB_eval]
  have col(i:Ix4):|V i|≤C:=by
    have sq:‖V i‖^2≤∑j:Ix4,‖V j‖^2:=
      Finset.single_le_sum (fun j _=>sq_nonneg ‖V j‖) (Finset.mem_univ i)
    have t:‖V i‖≤‖V‖:=by
      rw [PiLp.norm_eq_of_L2]
      exact (Real.sqrt_sq (norm_nonneg (V i))).symm.le.trans (Real.sqrt_le_sqrt sq)
    simpa only [Real.norm_eq_abs] using t.trans leg
  have one(i j:Ix4):|G z i j*(V i*V j)|≤B*C ^ 2:=by
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (row i j) (mul_le_mul (col i) (col j) (abs_nonneg _) C0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) B0
  calc
    _≤∑i:Ix4,|∑j:Ix4,G z i j*(V i*V j)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Ix4,∑j:Ix4,B*C ^ 2:=Finset.sum_le_sum (fun i _=>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>one i j)))
    _=16*B*C ^ 2:=by norm_num [Ix4,Finset.sum_const,nsmul_eq_mul] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_old_endpoint_of_one_genuine_fixed_alpha_metric_room_bounds_its_own_original_Killing_norm_by_its_measured_four_columns
