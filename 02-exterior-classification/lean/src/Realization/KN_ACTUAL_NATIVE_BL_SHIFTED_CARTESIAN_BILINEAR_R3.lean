import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_BUNDLED_METRIC_R2
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_COMPACT_COEFFICIENTS_R9

/-! Reexpress the original all-sphere Kerr--Newman BL tensor
in the actual r-M Cartesian directions. All formulas remain valid
on the rotation axis since they use polynomial angular columns. -/
namespace EMClassification.KNConverse
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def knActualShiftedCartesianBLSlots (q:ℝ) (n:Spatial) (t:ℝ) (u:Spatial) : KNModelVelocity :=
  ((t,spatialDot n u),fun i=>q*(u i-spatialDot n u*n i))

def knActualAxialCartesianRow (n u:Spatial) : ℝ:=n 0*u 1-n 1*u 0

theorem original_actual_shifted_Cartesian_BL_angular_and_radial_exact
    (n u v:Spatial) (q t w:ℝ) (N:spatialDot n n=1) :
    let U:=knActualShiftedCartesianBLSlots q n t u
    let V:=knActualShiftedCartesianBLSlots q n w v
    smoothAzimuthSphereForm n U.2=q*knActualAxialCartesianRow n u∧
    smoothAzimuthSphereForm n V.2=q*knActualAxialCartesianRow n v∧
    (U.2 0*V.2 0+U.2 1*V.2 1+U.2 2*V.2 2)
      =q^2*(spatialDot u v-spatialDot n u*spatialDot n v) := by
  intro U V
  constructor
  · dsimp [U,knActualShiftedCartesianBLSlots,smoothAzimuthSphereForm,knActualAxialCartesianRow]
    ring
  constructor
  · dsimp [V,knActualShiftedCartesianBLSlots,smoothAzimuthSphereForm,knActualAxialCartesianRow]
    ring
  · dsimp only [U,V,knActualShiftedCartesianBLSlots]
    let a:=spatialDot n u
    let b:=spatialDot n v
    have A : n 0*u 0+n 1*u 1+n 2*u 2=a:=by simp [a,spatialDot,Fin.sum_univ_three]
    have B : n 0*v 0+n 1*v 1+n 2*v 2=b:=by simp [b,spatialDot,Fin.sum_univ_three]
    have D : n 0*n 0+n 1*n 1+n 2*n 2=1:=by
      simpa only [spatialDot,Fin.sum_univ_three] using N
    change q*(u 0-a*n 0)*(q*(v 0-b*n 0))+q*(u 1-a*n 1)*(q*(v 1-b*n 1))+
      q*(u 2-a*n 2)*(q*(v 2-b*n 2))=q^2*(spatialDot u v-a*b)
    rw [show spatialDot u v=u 0*v 0+u 1*v 1+u 2*v 2 by simp [spatialDot,Fin.sum_univ_three]]
    linear_combination q^2*a*b*D-q^2*b*A-q^2*a*B

theorem original_same_BL_metric_has_full_shifted_Cartesian_components
    (P:Parameters) (r q t w:ℝ) (n u v:Spatial)
    (N:spatialDot n n=1) (S₀:wholeSphereSigma (radialA P r) P.spin n≠0) :
    let A:=radialA P r
    let D:=radialDelta P r
    let S:=wholeSphereSigma A P.spin n
    let U:=2*P.M*r-P.charge^2
    let d₁:=spatialDot n u
    let d₂:=spatialDot n v
    let j₁:=knActualAxialCartesianRow n u
    let j₂:=knActualAxialCartesianRow n v
    knActualWholeSphereExteriorBilinear A P.spin D n (knActualShiftedCartesianBLSlots q n t u)
      (knActualShiftedCartesianBLSlots q n w v)=
      (-1+U/S)*t*w-P.spin*q*(U/S)*(t*j₂+w*j₁)+S*q^2*spatialDot u v+
      (S/D-S*q^2)*d₁*d₂+P.spin^2*q^2*(1+U/S)*j₁*j₂ := by
  intro A D S U d₁ d₂ j₁ j₂
  let V:=knActualShiftedCartesianBLSlots q n t u
  let W:=knActualShiftedCartesianBLSlots q n w v
  obtain ⟨L₁,L₂,L₃⟩:=original_actual_shifted_Cartesian_BL_angular_and_radial_exact n u v q t w N
  change smoothAzimuthSphereForm n V.2=q*j₁ at L₁
  change smoothAzimuthSphereForm n W.2=q*j₂ at L₂
  change V.2 0*W.2 0+V.2 1*W.2 1+V.2 2*W.2 2=q^2*(spatialDot u v-d₁*d₂) at L₃
  change knActualWholeSphereExteriorBilinear A P.spin D n V W=_
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly A P.spin D 1 n V W).1]
  unfold wholeSphereKNExteriorMetric wholeSphereKNAngularPart wholeSphereKNeta
  simp only [L₁,L₂,L₃]
  have d:D=A-U:=by unfold D A U radialDelta radialA; ring
  have s:S=A-P.spin^2*(1-(n 2)^2):=rfl
  have sn:S≠0:=S₀
  change (-D)/S*(t-P.spin*(q*j₁))*(w-P.spin*(q*j₂))+S/D*d₁*d₂+
    (S*(q^2*(spatialDot u v-d₁*d₂))+P.spin^2*(A+S)/S*(q*j₁)*(q*j₂)
     -P.spin*A/S*(t*(q*j₂)+w*(q*j₁))+P.spin^2*(1-(n 2)^2)/S*t*w)=_
  simp only [div_eq_mul_inv]
  have si:S*S⁻¹=1:=mul_inv_cancel₀ sn
  have dd : -D*S⁻¹+P.spin^2*(1-(n 2)^2)*S⁻¹=-1+U*S⁻¹:=by
    rw [←add_mul,show -D+P.spin^2*(1-(n 2)^2)= -S+U by linarith only [d,s],
      add_mul,neg_mul,si]
  have jd : D*S⁻¹-A*S⁻¹= -U*S⁻¹:=by rw [←sub_mul]; congr 1; linarith only [d]
  have ja : (A+S)*S⁻¹-D*S⁻¹=1+U*S⁻¹:=by
    rw [←sub_mul,show A+S-D=S+U by linarith only [d],add_mul,si]
  linear_combination t*w*dd+P.spin*q*(t*j₂+w*j₁)*jd+P.spin^2*q^2*j₁*j₂*ja

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.original_actual_shifted_Cartesian_BL_angular_and_radial_exact
#print axioms EMClassification.KNConverse.original_same_BL_metric_has_full_shifted_Cartesian_components
