import C30RSeatEndsTheRealStationaryTransportBetweenVariableOriginalAffineCutsHasItsOwnLogarithmicMultiplierDifferentialWithNoAssumedTransverseDualFieldR4
import C30RSeatEndsEverySignedObserverGaugeOnTwoActualAffineMeasuresInTheSameTrueMaximalRayGivesTheExactRelativeAdvanceAndPositiveMultiplierR4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The charts can have different spacetime centres, angle coordinates and
gauge formulae. What is fixed is the observer-normalized *physical phase*
on the actual marked old cut. The identity isometry applied in these
two independent spacetime charts then gives exactly the coordinate
transformation law of the induced angular connection; no extension away
from the true section is assumed. -/
theorem the_actual_original_angular_connection_of_one_physical_phase_agrees_on_two_independent_writers_of_the_same_observer_marked_edge
    {X Y:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (H:ClassificationInput (M:=M) (S:=S))(p q:M)
    (j k:X→SpaceTimeModel)(j' k':Y→SpaceTimeModel)(change:X→Y)(x:X)
    (η:X→L[ℝ]ℝ)(η':Y→L[ℝ]ℝ)
    (smoothJ:DifferentiableAt ℝ j x)(smoothK:DifferentiableAt ℝ k x)
    (smoothJ':DifferentiableAt ℝ j' (change x))(smoothK':DifferentiableAt ℝ k' (change x))
    (smoothChange:DifferentiableAt ℝ change x)(nz:k x≠0)
    (physical:∀ᶠ y:X in 𝓝 x,j y∈(extChartAt STModel p).target ∧ j' (change y)∈(extChartAt STModel q).target ∧
      phaseOut p (j y,k y)=phaseOut q (j' (change y),k' (change y)))
    (orig:∀u:X,normCutPullNabla (coordTensor H.g p) j k x u=η u • k x)
    (recv:∀v:Y,normCutPullNabla (coordTensor H.g q) j' k' (change x) v=η' v • k' (change x)):
    η=η'.comp (fderiv ℝ change x):=by
  have zero:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  have both:∀ᶠ y:X in 𝓝 x,
      H.flow.eval 0 ((extChartAt STModel p).symm (j y))∈(extChartAt STModel q).source ∧
      H.stationWrite 0 p q (j y)=j' (change y) ∧
      fderiv ℝ (H.stationWrite 0 p q) (j y) (k y)=(1:ℝ) • k' (change y):=by
    filter_upwards [physical] with y m
    apply the_written_original_stationary_phase_equality_pays_both_the_event_and_the_vector_channel_of_the_same_native_translation H 0 p q (j y) (k y) (j' (change y)) (k' (change y)) 1 m.1 m.2.1
    rw [zero.2.2,m.2.2]
    apply Prod.ext
    · rfl
    · change _=(1:ℝ) • _
      rw [one_smul]
  ext u
  have pull:normCutPullNabla (coordTensor H.g q) (j'∘change) (k'∘change) x u=
      η' (fderiv ℝ change x u) • k' (change x):=by
    rw [← recv]
    unfold normCutPullNabla
    rw [fderiv_comp x smoothJ' smoothChange,fderiv_comp x smoothK' smoothChange]
    rfl
  have eq:=the_authentic_stationary_multiplier_of_one_physical_line_has_the_difference_of_its_two_induced_original_connections_as_log_derivative
    H 0 p q j k (j'∘change) (k'∘change) (fun _:X=>(1:ℝ)) x u (η u) (η' (fderiv ℝ change x u))
    physical.self_of_nhds.1 both.self_of_nhds.1 smoothJ smoothK (smoothJ'.comp x smoothChange) (smoothK'.comp x smoothChange)
    (differentiableAt_const (1:ℝ)) zero_lt_one nz (both.mono (fun _ h=>h.2.1)) (both.mono (fun _ h=>h.2.2)) (orig u) pull
  change fderiv ℝ (fun _:X=>Real.log 1) x u=η u-η' (fderiv ℝ change x u) at eq
  have co:HasFDerivAt (fun _:X=>Real.log (1:ℝ)) (0:X→L[ℝ]ℝ) x:=hasFDerivAt_const _ _
  rw [co.fderiv,ContinuousLinearMap.zero_apply] at eq
  exact sub_eq_zero.mp eq.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_angular_connection_of_one_physical_phase_agrees_on_two_independent_writers_of_the_same_observer_marked_edge