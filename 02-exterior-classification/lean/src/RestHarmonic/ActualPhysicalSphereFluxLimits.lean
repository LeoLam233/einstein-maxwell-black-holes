import integration_tod3.RestActualChargeDirectionLimits

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 RestNewton
open scoped Topology BigOperators ENNReal
noncomputable section
set_option autoImplicit false

def restActualPhysicalOrientedFarDensity (B : Cov2) (τ σ r : ℝ) (n : GraphUnitSphere) : ℝ :=
  ∑ i : Ix3,n.val i*restActualWeightedOrientedCyclic B τ σ r n i

def restActualPhysicalOrientedFarSphericalAverage (B : Cov2) (τ σ r : ℝ) : ℝ :=
  restActualSphereNormalizedAverage (restActualPhysicalOrientedFarDensity B τ σ r)

theorem rest_actual_unit_direction_sumSquares (n : GraphUnitSphere) :
    (∑ i : Ix3,(n.val i)^2)=1 := by
  have H : ‖n.val‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp n.property
  rw [←EuclideanSpace.real_norm_sq_eq,H,one_pow]

theorem rest_actual_moving_angular_charge_from_all_three_cyclic_slots
    (B : Cov2) (τ σ c : ℝ) (n : ℝ→GraphUnitSphere)
    (P : ∀ i : Ix3,Tendsto (fun r=>restActualWeightedOrientedCyclic B τ σ r (n r) i-c*(n r).val i)
      atTop (𝓝 0)) :
    Tendsto (fun r=>restActualPhysicalOrientedFarDensity B τ σ r (n r)) atTop (𝓝 c) := by
  let w (i : Ix3) (r : ℝ) := restActualWeightedOrientedCyclic B τ σ r (n r) i-c*(n r).val i
  have V (i : Ix3) : Tendsto (fun r=>(n r).val i*w i r) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε ε0
    filter_upwards [Metric.tendsto_nhds.1 (P i) ε ε0] with r h
    have n1 : ‖(n r).val‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp (n r).property
    have D : |(n r).val i|≤1 := (PiLp.norm_apply_le (n r).val i).trans_eq n1
    change dist (w i r) 0<ε at h
    rw [Real.dist_eq,sub_zero] at h ⊢
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right D (abs_nonneg _)).trans_eq (one_mul _)).trans_lt h
  have T := ((V 0).add (V 1)).add (V 2)
  simp only [add_zero] at T
  have T' : Tendsto (fun r=>∑ i : Ix3,(n r).val i*w i r) atTop (𝓝 0) := by
    simpa only [Fin.sum_univ_three] using T
  have E := T'.add (tendsto_const_nhds : Tendsto (fun _ : ℝ=>c) atTop (𝓝 c))
  rw [zero_add] at E
  apply E.congr
  intro r
  unfold restActualPhysicalOrientedFarDensity w
  have U (i : Ix3) : (n r).val i*(restActualWeightedOrientedCyclic B τ σ r (n r) i-c*(n r).val i)=
    (n r).val i*restActualWeightedOrientedCyclic B τ σ r (n r) i-c*(n r).val i^2 := by ring
  simp_rw [U]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,rest_actual_unit_direction_sumSquares,mul_one,sub_add_cancel]

theorem rest_actual_same_two_fields_oriented_far_sphere_flux_limits
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (hI : ∀ᶠ r in atTop,Integrable (restActualPhysicalOrientedFarDensity C.faraday τ C.orientation r)
      (volume : Measure SpaceModel).toSphere)
    (hJ : ∀ᶠ r in atTop,Integrable (restActualPhysicalOrientedFarDensity
      (restWrittenSignedDual C.orientation C.metric C.faraday) τ C.orientation r)
      (volume : Measure SpaceModel).toSphere) :
    let B := restWrittenSignedDual C.orientation C.metric C.faraday
    let μ (m : Bool) := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ (.inr m)))
    Tendsto (fun r=>restActualPhysicalOrientedFarSphericalAverage B τ C.orientation r) atTop (𝓝 (μ false)) ∧
    Tendsto (fun r=>restActualPhysicalOrientedFarSphericalAverage C.faraday τ C.orientation r)
      atTop (𝓝 (-μ true)) := by
  constructor
  · apply rest_actual_sphere_average_limit_from_all_moving_directions _ _ _ hJ
    intro n
    apply rest_actual_moving_angular_charge_from_all_three_cyclic_slots _ _ _ _ n
    intro i
    exact (rest_actual_two_physical_sphere_charge_moving_cyclic_reads L tail n i).2
  · apply rest_actual_sphere_average_limit_from_all_moving_directions _ _ _ hI
    intro n
    apply rest_actual_moving_angular_charge_from_all_three_cyclic_slots _ _ _ _ n
    intro i
    have M := (rest_actual_two_physical_sphere_charge_moving_cyclic_reads L tail n i).1
    simpa only [neg_mul,sub_neg_eq_add] using M

#print axioms rest_actual_moving_angular_charge_from_all_three_cyclic_slots
#print axioms rest_actual_same_two_fields_oriented_far_sphere_flux_limits
end
end EMClassification.Tod3.RestHarmonic
