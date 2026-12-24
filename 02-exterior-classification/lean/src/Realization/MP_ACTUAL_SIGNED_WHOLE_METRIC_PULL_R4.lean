import TOD2_REALIZATION_MP_ACTUAL_SIGNED_ROOT_CLOCK_AND_ORIENTATION_R2
import TOD2_REALIZATION_MP_ACTUAL_OPPOSITE_COLLAR_SEPARATION_R3
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_FARADAY_ROW_R2
import TOD2_REALIZATION_MP_ACTUAL_FINITE_CLOCK_SLAB

/-! All bilinear spatial/time slots of the original MP metric pull
to its physical signed collar through the exact positive-radius
blow-up and the actual singular clock shear. -/
namespace EMClassification.MPCenters
open Set Function Topology
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {k:ℕ}
local notation "V" => KNConverse.KNModelVelocity

def mpActualPhysicalSingularClockShift (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×ℝ×Spatial) :
    ℝ×Spatial :=
  (x.1-ε*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) x.2.1,
    P.actualMPBlowupPosition i x.2.1 x.2.2)

def mpActualPhysicalSingularClockShiftVelocity (P:MPCenters k) (i:Fin k) (ε r:ℝ)
    (n:Spatial) (w:V) : ℝ×Spatial :=
  (w.1.1-ε*(P.mass i/r+P.actualMPRegularBase i)^2*w.1.2,w.1.2 • n+r • w.2)

theorem mp_actual_clock_shift_has_same_exact_tangent_to_new_Cartesian_model
    (P:MPCenters k) (i:Fin k) (ε s r:ℝ) (n:Spatial) (w:V) (r0:0<r) :
    HasDerivAt (fun t:ℝ=>P.mpActualPhysicalSingularClockShift i ε
      (s+t*w.1.1,r+t*w.1.2,n+t • w.2))
      (P.mpActualPhysicalSingularClockShiftVelocity i ε r n w) 0 := by
  have T : HasDerivAt (fun t:ℝ=>s+t*w.1.1) w.1.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w.1.1).const_add s
  have R : HasDerivAt (fun t:ℝ=>r+t*w.1.2) w.1.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w.1.2).const_add r
  have N : HasDerivAt (fun t:ℝ=>n+t • w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w.2).const_add n
  have h := (norm_MP_actual_shift_primitive_derivative (P.mass i) (P.actualMPRegularBase i) r r0).comp_of_eq 0 R (by simp)
  have K := (R.smul N).const_add (P.center i)
  have W := ((T.sub (h.const_mul ε)).hasFDerivAt.prodMk K.hasFDerivAt).hasDerivAt
  have Z : HasDerivAt (fun t:ℝ=>P.mpActualPhysicalSingularClockShift i ε
      (s+t*w.1.1,r+t*w.1.2,n+t • w.2))
      (w.1.1-ε*((P.mass i/r+P.actualMPRegularBase i)^2*w.1.2),w.1.2 • n+r • w.2) 0 := by
    simpa [mpActualPhysicalSingularClockShift,actualMPBlowupPosition,Function.comp_apply,
      Pi.sub_apply,Pi.smul_apply,add_comm] using W
  apply Z.congr_deriv
  unfold mpActualPhysicalSingularClockShiftVelocity
  congr 1
  ring

theorem mp_actual_signed_spatial_blowup_on_true_tangent
    (r:ℝ) (n:Spatial) (u v:V) (N:spatialDot n n=1)
    (Nu:spatialDot n u.2=0) (Nv:spatialDot n v.2=0) :
    spatialDot (u.1.2 • n+r • u.2) (v.1.2 • n+r • v.2)=
      u.1.2*v.1.2+r^2*spatialDot u.2 v.2 := by
  unfold spatialDot at N Nu Nv ⊢
  simp only [Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linear_combination (u.1.2*v.1.2)*N+(r*v.1.2)*Nu+(u.1.2*r)*Nv

theorem mp_actual_signed_whole_metric_exactly_is_original_positive_collar_pull
    (P:MPCenters k) (i:Fin k) (ε s r:ℝ) (n:Spatial) (u v:V)
    (e:ε^2=1) (r0:0<r) (N:spatialDot n n=1)
    (Nu:spatialDot n u.2=0) (Nv:spatialDot n v.2=0)
    (S:∀j,P.actualMPBlowupPosition i r n≠P.center j)
    (A:P.mpSignedCollarDenominator i (r,n)≠0) :
    P.metric (s,⟨P.actualMPBlowupPosition i r n,S⟩)
      (P.mpActualPhysicalSingularClockShiftVelocity i ε r n u)
      (P.mpActualPhysicalSingularClockShiftVelocity i ε r n v)=
      P.mpActualSignedNativeMetric i ε (r,n) u v := by
  let Y:P.Exterior:=⟨P.actualMPBlowupPosition i r n,S⟩
  let H:= P.H Y
  let H₀:=P.mass i/r+P.actualMPRegularBase i
  have h0 : H≠0 := (lt_of_lt_of_le zero_lt_one (norm_mp_actual_harmonic_margin P Y).1).ne'
  obtain ⟨T,C,D,B⟩:=P.mpSignedCollar_four_metric_coefficients_read_true i ε r n r0 N S A
  change -(H⁻¹)^2=P.mpSignedCollarMetricTime i (r,n) at T
  change ε*(H₀/H)^2=P.mpSignedCollarMetricCross i ε (r,n) at C
  change H^2-H₀^4/H^2=P.mpSignedCollarMetricRadial i (r,n) at D
  change (r*H)^2=P.mpSignedCollarMetricAngular i (r,n) at B
  unfold metric mpActualPhysicalSingularClockShiftVelocity mpActualSignedNativeMetric mpSignedActualRadialTime
  simp only [←T,←C,←D,←B]
  simp only [mp_actual_signed_spatial_blowup_on_true_tangent r n u v N Nu Nv]
  change -(H^2)⁻¹*(u.1.1-ε*H₀^2*u.1.2)*(v.1.1-ε*H₀^2*v.1.2)+
    H^2*(u.1.2*v.1.2+r^2*spatialDot u.2 v.2)=
    -(H⁻¹)^2*u.1.1*v.1.1+ε*(H₀/H)^2*(u.1.1*v.1.2+u.1.2*v.1.1)+
    (H^2-H₀^4/H^2)*u.1.2*v.1.2+(r*H)^2*spatialDot u.2 v.2
  field_simp [h0]
  ring_nf
  rw [e]
  ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_clock_shift_has_same_exact_tangent_to_new_Cartesian_model
#print axioms EMClassification.MPCenters.mp_actual_signed_spatial_blowup_on_true_tangent
#print axioms EMClassification.MPCenters.mp_actual_signed_whole_metric_exactly_is_original_positive_collar_pull
