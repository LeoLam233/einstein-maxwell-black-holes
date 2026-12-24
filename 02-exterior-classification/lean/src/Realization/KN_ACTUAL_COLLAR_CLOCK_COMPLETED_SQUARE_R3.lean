import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_BUNDLED_METRIC_R2

/-! The exact original signed KN metric has a smooth all-pole
positive clock kernel. Complete the real spherical angular square
without dividing by sinθ or by the horizon factor Δ. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity

def knNativeShiftedSphereVelocity (A a:ℝ) (n:Fin 3→ℝ) (v:E) : Fin 3→ℝ :=
  fun i=>v.2 i-(a*v.1.1/A)*actualAxisTangent n i

def knNativeSphereEuclideanSquare (v:Fin 3→ℝ) : ℝ :=
  (v 0)^2+(v 1)^2+(v 2)^2

theorem kn_native_angular_square_is_exact_same_radial_rotation
    (A a:ℝ) (n:Fin 3→ℝ) (v:E) (A0:A≠0)
    (S0:wholeSphereSigma A a n≠0) (N:actualSphereSquare n=1) :
    let K:=knNativeShiftedSphereVelocity A a n v
    let b:=smoothAzimuthSphereForm n K
    let S:=wholeSphereSigma A a n
    wholeSphereKNAngularPart A a n v v=
      S*knNativeSphereEuclideanSquare K+(a^2*(A+S)/S)*b^2∧
    wholeSphereKNeta a n v=S/A*v.1.1-a*b := by
  intro K b S
  let s:=actualAxisSquare n
  let w0:=a*v.1.1/A
  let z:=smoothAzimuthSphereForm n v.2
  have sEq : 1-(n 2)^2=s := by
    unfold actualSphereSquare at N
    unfold s actualAxisSquare
    linarith only [N]
  have sig : S=A-a^2*s := by unfold S wholeSphereSigma; rw [sEq]
  have bEq : b=z-w0*s := by
    simp [b,K,knNativeShiftedSphereVelocity,smoothAzimuthSphereForm,actualAxisTangent,s,actualAxisSquare,w0,z]
    ring
  have kEq : knNativeSphereEuclideanSquare K=
      knNativeSphereEuclideanSquare v.2-2*w0*z+w0^2*s := by
    simp [K,knNativeShiftedSphereVelocity,knNativeSphereEuclideanSquare,actualAxisTangent,
      w0,z,s,actualAxisSquare,smoothAzimuthSphereForm]
    ring
  constructor
  · unfold wholeSphereKNAngularPart
    change S*(v.2 0*v.2 0+v.2 1*v.2 1+v.2 2*v.2 2)+a^2*(A+S)/S*z*z-
      a*A/S*(v.1.1*z+v.1.1*z)+a^2*(1-(n 2)^2)/S*v.1.1*v.1.1=_
    rw [sEq,kEq,bEq]
    unfold knNativeSphereEuclideanSquare w0
    field_simp [A0,S0,show S≠0 from S0]
    rw [sig]
    ring
  · unfold wholeSphereKNeta
    change v.1.1-a*z=S/A*v.1.1-a*b
    rw [bEq,sig]
    unfold w0
    field_simp [A0]
    ring

theorem kn_native_signed_clock_kernel_exact_square_at_arbitrary_axis
    (A a Δ ε:ℝ) (n:Fin 3→ℝ) (v:E) (A0:A≠0)
    (S0:wholeSphereSigma A a n≠0) (N:actualSphereSquare n=1) (ε2:ε^2=1)
    (clock:v.1.1=ε*v.1.2) :
    let K:=knNativeShiftedSphereVelocity A a n v
    let b:=smoothAzimuthSphereForm n K
    let S:=wholeSphereSigma A a n
    let X:=v.1.2-ε*a*A/(2*S)*b
    let H:=ε*S/A*X-(a/2)*b
    knActualWholeSphereSignedBilinear A a Δ ε n v v=
      (2*S/A)*X^2+S*knNativeSphereEuclideanSquare K+
      (a^2*(A/2+S)/S)*b^2-(Δ/S)*H^2 := by
  intro K b S X H
  obtain ⟨Ang,eta⟩:=kn_native_angular_square_is_exact_same_radial_rotation A a n v A0 S0 N
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly A a Δ ε n v v).2]
  unfold wholeSphereKNSignedCollarMetric
  change wholeSphereKNAngularPart A a n v v=
    S*knNativeSphereEuclideanSquare K+(a^2*(A+S)/S)*b^2 at Ang
  change wholeSphereKNeta a n v=S/A*v.1.1-a*b at eta
  rw [Ang,eta]
  have etaH : S/A*v.1.1-a*b=H := by
    rw [clock]
    unfold H X
    field_simp [A0,S0,show S≠0 from S0]
    ring_nf
    simp only [ε2]
    ring
  change (-Δ)/S*(S/A*v.1.1-a*b)*(S/A*v.1.1-a*b)+
    ε*((S/A*v.1.1-a*b)*v.1.2+(S/A*v.1.1-a*b)*v.1.2)+
    (S*knNativeSphereEuclideanSquare K+(a^2*(A+S)/S)*b^2)=_
  rw [etaH]
  have hε : (ε-1)*(ε+1)=0 := by nlinarith only [ε2]
  have hε' : ε=1∨ε= -1 := (mul_eq_zero.mp hε).imp
    (fun H=>sub_eq_zero.mp H) (fun H=> by linarith only [H])
  have nz : S≠0:=S0
  have hcross : ε*(H*v.1.2+H*v.1.2)+(a^2*(A+S)/S)*b^2=
      (2*S/A)*X^2+(a^2*(A/2+S)/S)*b^2 := by
    unfold H X
    rcases hε' with HE|HE <;> rw [HE] <;> field_simp [A0,nz] <;> ring
  linear_combination hcross

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_angular_square_is_exact_same_radial_rotation
#print axioms EMClassification.KNConverse.kn_native_signed_clock_kernel_exact_square_at_arbitrary_axis
