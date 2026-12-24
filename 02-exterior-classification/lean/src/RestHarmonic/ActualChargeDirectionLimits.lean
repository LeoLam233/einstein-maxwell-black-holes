import integration_tod3.RestActualPhysicalChargePointErrors
import integration_tod3.RestActualSphereAverageLimit

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualFarSpherePoint (r : ℝ) (n : GraphUnitSphere) : SpaceModel :=
  r • n.val

def restActualWeightedOrientedCyclic (B : Cov2) (τ σ r : ℝ)
    (n : GraphUnitSphere) (i : Ix3) : ℝ :=
  r^2*σ*restActualCyclicSpatial B (restTimeWrittenSlice τ (restActualFarSpherePoint r n)) i

theorem rest_actual_farSpherePoint_norm (r : ℝ) (r0 : 0≤r) (n : GraphUnitSphere) :
    ‖restActualFarSpherePoint r n‖=r := by
  have H : ‖n.val‖=1 := by
    have E := mem_sphere.mp n.property
    rwa [dist_zero_right] at E
  unfold restActualFarSpherePoint
  rw [norm_smul,Real.norm_of_nonneg r0,H,mul_one]

theorem rest_actual_farSpherePoint_normalized_component
    (r : ℝ) (r0 : r≠0) (n : GraphUnitSphere) (i : Ix3) :
    restActualFarSpherePoint r n i/r=n.val i := by
  change r*n.val i/r=n.val i
  field_simp [r0]

theorem rest_actual_far_charge_r2_error_zero
    (f : ℝ→ℝ) (A : ℝ) (_A0 : 0≤A)
    (h : ∀ᶠ r in atTop,|f r|≤A/r^3) :
    Tendsto (fun r=>r^2*f r) atTop (𝓝 0) := by
  have T := (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0)).const_mul A
  simp only [mul_zero] at T
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ T
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with r hr r1
  have r0 : 0<r := zero_lt_one.trans_le r1
  rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq ?_
  field_simp [r0.ne']

theorem rest_actual_two_physical_sphere_charge_moving_cyclic_reads
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (n : ℝ→GraphUnitSphere) (i : Ix3) :
    let B := restWrittenSignedDual C.orientation C.metric C.faraday
    let μ (m : Bool) := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ (.inr m)))
    Tendsto (fun r=>restActualWeightedOrientedCyclic C.faraday τ C.orientation r (n r) i+
      μ true*(n r).val i) atTop (𝓝 0) ∧
    Tendsto (fun r=>restActualWeightedOrientedCyclic B τ C.orientation r (n r) i-
      μ false*(n r).val i) atTop (𝓝 0) := by
  let x := fun r=>restActualFarSpherePoint r (n r)
  let z := fun r=>restTimeWrittenSlice τ (x r)
  let σ := C.orientation
  let B := restWrittenSignedDual σ C.metric C.faraday
  let μ (m : Bool) := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ (.inr m)))
  let d (m : Bool) (r : ℝ) := graphDir (endUnitAxis i) (C.state τ (.inr m)) (x r)
  let e (r : ℝ) := σ*restActualCyclicSpatial C.faraday (z r) i-d true r
  let g (r : ℝ) := σ*restActualCyclicSpatial B (z r) i+d false r
  obtain ⟨R,R1,A,A0,H⟩ := rest_actual_far_oriented_two_charge_component_errors L tail
  have radii : ∀ᶠ r in atTop,‖x r‖=r :=
    (eventually_ge_atTop (0:ℝ)).mono (fun r r0=>rest_actual_farSpherePoint_norm r r0 (n r))
  have rateE : ∀ᶠ r in atTop,|e r|≤A/r^3 := by
    filter_upwards [eventually_gt_atTop R,radii] with r hr u
    have H' := (H (x r) (by rwa [u]) i).1
    change |e r|≤A/‖x r‖^3 at H'
    rwa [u] at H'
  have rateG : ∀ᶠ r in atTop,|g r|≤A/r^3 := by
    filter_upwards [eventually_gt_atTop R,radii] with r hr u
    have H' := (H (x r) (by rwa [u]) i).2
    change |g r|≤A/‖x r‖^3 at H'
    rwa [u] at H'
  have P := rest_actual_far_charge_r2_error_zero e A A0 rateE
  have Q := rest_actual_far_charge_r2_error_zero g A A0 rateG
  have T (m : Bool) : Tendsto (fun r=>r^2*d m r+μ m*(n r).val i) atTop (𝓝 0) := by
    have D := (rest_actual_original_critical_read_on_any_moving_sphere L (.inr m) x radii).2 i
    apply D.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have r0 : 0<r := zero_lt_one.trans_le hr
    rw [show x r i/r=(n r).val i from rest_actual_farSpherePoint_normalized_component r r0.ne' (n r) i]
  constructor
  · have E := P.add (T true)
    rw [zero_add] at E
    exact E.congr (fun r=>by unfold e restActualWeightedOrientedCyclic; ring)
  · have E := Q.sub (T false)
    rw [sub_zero] at E
    exact E.congr (fun r=>by unfold g restActualWeightedOrientedCyclic; ring)

#print axioms rest_actual_farSpherePoint_norm
#print axioms rest_actual_two_physical_sphere_charge_moving_cyclic_reads
end
end EMClassification.Tod3.RestHarmonic