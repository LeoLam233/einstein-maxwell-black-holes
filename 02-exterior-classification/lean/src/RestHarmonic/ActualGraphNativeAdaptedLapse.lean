import integration_tod3.RestActualGraphNativeAdaptedMetric
import integration_tod3.RestActualMetricProducedFoliationNormal

/-! Identify the positive coordinate lapse using the *same* physical unit
normal and the true adapted frame. These are pointwise statements, so
they also apply in each mutually compatible physical ambient chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem rest_mass_actual_linear_maps_match_on_true_spacetime_axes
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : SpaceTimeModel→L[ℝ] W) (h : ∀ i : Ix4,A (eAxis i)=B (eAxis i)) : A=B := by
  ext v
  calc
    A v=A (∑ i : Ix4,v i • eAxis i) := congrArg A (sum_smul_eAxis v).symm
    _=B (∑ i : Ix4,v i • eAxis i) := by simp only [map_sum,map_smul,h]
    _=B v := congrArg B (sum_smul_eAxis v)

theorem rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots
    (f : SpaceTimeModel→SpaceTimeModel) (B : Cov2) (z : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f z) (u v : SpaceTimeModel) :
    chartB (actualCoordinatePull f B) z u v=
      chartB B (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) := by
  let L := fderiv ℝ f z
  let G := actualCoordinatePull f B
  have S (i : Ix4) : chartB G z (eAxis i)=(chartB B (f z) (L (eAxis i))).comp L := by
    apply rest_mass_actual_linear_maps_match_on_true_spacetime_axes
    intro j
    change chartB G z (eAxis i) (eAxis j)=chartB B (f z) (L (eAxis i)) (L (eAxis j))
    rw [chartB_axes]
    exact actual_coordinatePull_chartB f B z hf i j
  let A := (ContinuousLinearMap.apply ℝ ℝ v).comp (chartB G z)
  let D := ((ContinuousLinearMap.apply ℝ ℝ (L v)).comp (chartB B (f z))).comp L
  have E : A=D := by
    apply rest_mass_actual_linear_maps_match_on_true_spacetime_axes
    intro i
    exact congrArg (fun P : SpaceTimeModel→L[ℝ]ℝ=>P v) (S i)
  exact congrArg (fun P : SpaceTimeModel→L[ℝ]ℝ=>P u) E

theorem rest_mass_actual_positive_lapse_is_unique_for_same_unit_normal
    (G : Cov2) (z : SpaceTimeModel) (K : MetricConnectionAt G z)
    (hL : (G z).det<0) (hS : 0<(restMassPhysicalSpatialBlock G z).det)
    (n : SpaceTimeModel) (hunit : chartB G z n n= -1)
    (hsp : ∀ i : Ix3,chartB G z n (eAxis i.succ)=0)
    (htime : chartB G z n (eAxis 0)<0) :
    restMassTrueGraphLapse G z= -chartB G z n (eAxis 0) := by
  let w := fun _ : SpaceTimeModel=>n
  let N := fun _ : SpaceTimeModel=> -chartB G z n (eAxis 0)
  have hc (i : Ix4) : writtenKillingOne G w z i=if i=0 then -N z else 0 := by
    refine Fin.cases ?_ (fun j=>?_) i
    · change chartB G z n (eAxis 0)=if (0:Ix4)=0 then -(-chartB G z n (eAxis 0)) else 0
      simp
    · change chartB G z n (eAxis j.succ)=if j.succ=(0:Ix4) then -N z else 0
      rw [ite_eq_right (Fin.succ_ne_zero j)]
      exact hsp j
  have V := rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial G w N z K hL
    (neg_pos.mpr htime) hunit hc
  obtain ⟨n0,_,unit,lower⟩ :=
    rest_mass_true_graph_normal_really_future_and_unit G z K hL hS
  have V' := rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial G
    (restMassTrueGraphNormal G) (restMassTrueGraphLapse G) z K hL n0 unit lower
  exact mul_right_cancel₀ (Real.sqrt_pos_of_pos hS).ne' (V'.symm.trans V)

theorem rest_mass_actual_adapted_lapse_reads_original_physical_normal
    (F : SpaceTimeModel→SpaceTimeModel) (B : Cov2) (z : SpaceTimeModel)
    (hF : DifferentiableAt ℝ F z) (n T : SpaceTimeModel) (c : ℝ)
    (c0 : 0<c)
    (normalUnit : chartB B (F z) n n= -1)
    (normalSpace : ∀ i : Ix3,chartB B (F z) n (fderiv ℝ F z (eAxis i.succ))=0)
    (normalFuture : chartB B (F z) n T<0)
    (timeAxis : fderiv ℝ F z (eAxis 0)=c • T)
    (G : Cov2)
    (hG : G z=actualCoordinatePull F B z)
    (K : MetricConnectionAt G z)
    (hL : (G z).det<0) (hS : 0<(restMassPhysicalSpatialBlock G z).det)
    (onto : Function.Surjective (fderiv ℝ F z)) :
    restMassTrueGraphLapse G z= -c*chartB B (F z) n T := by
  obtain ⟨v,eq⟩ := onto n
  have ec (u w : SpaceTimeModel) :
      chartB G z u w=chartB B (F z) (fderiv ℝ F z u) (fderiv ℝ F z w) := by
    have e₁ := rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F B z hF u w
    simp only [chartB_eval] at e₁ ⊢
    rw [hG]
    exact e₁
  have P : chartB G z v (eAxis 0)=c*chartB B (F z) n T := by
    rw [ec,eq,timeAxis,map_smul,smul_eq_mul]
  rw [rest_mass_actual_positive_lapse_is_unique_for_same_unit_normal G z K hL hS v
    (by rw [ec,eq]; exact normalUnit) (fun i=>by rw [ec,eq]; exact normalSpace i)
    (by rw [P]; exact mul_neg_of_pos_of_neg c0 normalFuture),P,neg_mul]

#print axioms rest_mass_actual_linear_maps_match_on_true_spacetime_axes
#print axioms rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots
#print axioms rest_mass_actual_positive_lapse_is_unique_for_same_unit_normal
#print axioms rest_mass_actual_adapted_lapse_reads_original_physical_normal
end
end EMClassification.Tod3.RestHarmonic
