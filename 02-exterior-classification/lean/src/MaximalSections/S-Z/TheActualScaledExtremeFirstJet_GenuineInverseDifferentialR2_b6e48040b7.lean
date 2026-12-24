import C30RTod5TheActualInverseChargedSwitchSendsItsLapseScaledNegativeDriftExactlyToTheInstalledTimeOnePhase
import C30RSeatEndsTheOriginalChargedExtremeEndOfTheMatchedExteriorPaysTheUniformFirstJetOfEveryActualInstalledCanonicalClosedSwitchOfItselfOnTheLiteralCofinalOuterAndInnerDoubleR5

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "M₄" => (Matrix Ix4 Ix4 ℝ)

theorem c30rTod5_the_native_actual_coordinate_matrix_applies_as_the_same_real_frechet_derivative
    (h:E→E)(z v:E)(hd:DifferentiableAt ℝ h z):
    actualFillingHeightMatrixApply (actualChartJacobian h z) v=fderiv ℝ h z v := by
  let D:=fderiv ℝ h z
  have de : (∑ j:Ix4,v j • eAxis j)=v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four,PiLp.smul_apply, eAxis]
  have view : D v=∑ j:Ix4,v j • D (eAxis j) := by
    conv_lhs=>rw [←de]
    rw [map_sum]
    simp only [map_smul]
  apply PiLp.ext
  intro i
  change ((actualChartJacobian h z).mulVec (fun j=>v j)) i=(D v) i
  rw [view]
  simp only [Matrix.mulVec,dotProduct,actual_axis_jacobian h z hd]
  fin_cases i <;> simp [Fin.sum_univ_four,PiLp.smul_apply, D] <;> ring

/-- An input to the actual all-parameter extremal closed shoulders uses
the first jet of the completed nonlinear active matrix, not the
unmodified original tensor. The limiting shell and its vector are chosen
before the physical scale and before the actual signed point. -/
theorem c30rTod5_the_same_actual_active_extreme_first_jet_retains_the_transported_compensated_time_direction_on_every_small_physical_scale
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (Kc:IsCompact K)
    (M : Y→M₄) (V : Y→E) (Mc:ContinuousOn M K) (Vc:ContinuousOn V K)
    (strict : ∀ p∈K,actualFillingPair4 (M p) (V p) (V p)<0)
    (B:ℝ)(Bp:0≤B):
    ∃ ε₀>0,∀ (p:Y),p∈K→∀ (G model:Cov2)(h:E→E)(z v:E)(ε a:ℝ),
      0<ε→ε<ε₀→a≠0→DifferentiableAt ℝ h z→fderiv ℝ h z (V p)=a • v →
      model z=M p →
      ‖actualPhysicalFullMetricJet (fun w=>(actualChartJacobian h w).transpose*(G w)*actualChartJacobian h w) z -
        actualPhysicalFullMetricJet model z‖≤B*ε →
      actualFillingPair4 (G z) v v<0 := by
  obtain ⟨η,hη,bounds⟩:=
    c30rTod5_one_compact_original_active_model_direction_pays_its_actual_timelike_stationary_band_velocity_in_the_same_changed_coframe
      K Kc M V Mc Vc strict
  let ε₀:=η/(1+B)
  have b0:0<1+B:=by linarith only [Bp]
  have e0:0<ε₀:=div_pos hη b0
  refine ⟨ε₀,e0,?_⟩
  intro p hp G model h z v ε a pe small aa hd hv eq jet
  let J:=actualChartJacobian h z
  have w : actualFillingHeightMatrixApply J (V p)=a • v :=
    (c30rTod5_the_native_actual_coordinate_matrix_applies_as_the_same_real_frechet_derivative h z (V p) hd).trans hv
  have close : B*ε<η:=by
    have H:ε*(1+B)<η:=(lt_div_iff₀ b0).mp small
    nlinarith only [H,pe]
  apply bounds p hp (G z) J v a aa w
  rw [dist_eq_norm,←eq]
  have f := norm_fst_le (actualPhysicalFullMetricJet
    (fun w=>(actualChartJacobian h w).transpose*(G w)*actualChartJacobian h w) z -
      actualPhysicalFullMetricJet model z)
  exact (f.trans jet).trans_lt close

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_actual_coordinate_matrix_applies_as_the_same_real_frechet_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_active_extreme_first_jet_retains_the_transported_compensated_time_direction_on_every_small_physical_scale
