import TOD2_REALIZATION_KN_ACTUAL_COLLAR_CLOCK_COMPLETED_SQUARE_R3

/-! The exact same signed collar bilinear form is positive on the
true clock-zero hyperplane dt−εdr=0, uniformly through a simple or
double root and with either ε. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity

theorem kn_actual_signed_native_clock_kernel_is_strictly_spacelike
    (A a Δ ε:ℝ) (n:Fin 3→ℝ) (v:E) (Ap:0<A) (Sp:0<wholeSphereSigma A a n)
    (N:actualSphereSquare n=1) (ε2:ε^2=1) (small:Δ≤A/2)
    (clock:v.1.1=ε*v.1.2) (v0:v≠0) :
    0<knActualWholeSphereSignedBilinear A a Δ ε n v v := by
  let S:=wholeSphereSigma A a n
  let K:=knNativeShiftedSphereVelocity A a n v
  let b:=smoothAzimuthSphereForm n K
  let X:=v.1.2-ε*a*A/(2*S)*b
  let H:=ε*S/A*X-(a/2)*b
  have sp:0<S:=Sp
  have Hsq := kn_native_signed_clock_kernel_exact_square_at_arbitrary_axis A a Δ ε n v Ap.ne' Sp.ne' N ε2 clock
  change knActualWholeSphereSignedBilinear A a Δ ε n v v=
      (2*S/A)*X^2+S*knNativeSphereEuclideanSquare K+(a^2*(A/2+S)/S)*b^2-(Δ/S)*H^2 at Hsq
  have Q : H^2≤2*(S/A)^2*X^2+(a^2/2)*b^2 := by
    have F : 0≤(ε*S/A*X+(a/2)*b)^2 := sq_nonneg _
    have G : (ε*S/A*X)^2=(S/A)^2*X^2 := by
      calc
        _=ε^2*(S/A)^2*X^2 := by ring
        _=_ := by rw [ε2,one_mul]
    unfold H
    nlinarith only [F,G]
  have HΔ : (Δ/S)*H^2≤(A/2/S)*H^2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right small sp.le) (sq_nonneg _)
  have HQ : (A/2/S)*H^2≤(A/2/S)*(2*(S/A)^2*X^2+(a^2/2)*b^2) :=
    mul_le_mul_of_nonneg_left Q (by positivity)
  have E₀ : (2*S/A)*X^2+S*knNativeSphereEuclideanSquare K+(a^2*(A/2+S)/S)*b^2-
      (A/2/S)*(2*(S/A)^2*X^2+(a^2/2)*b^2)=
      (S/A)*X^2+S*knNativeSphereEuclideanSquare K+(a^2*(A/4+S)/S)*b^2 := by
    field_simp [Ap.ne',sp.ne']
    ring
  have Lower : (S/A)*X^2+S*knNativeSphereEuclideanSquare K+(a^2*(A/4+S)/S)*b^2≤
      knActualWholeSphereSignedBilinear A a Δ ε n v v := by
    rw [←E₀,Hsq]
    linarith only [HΔ,HQ]
  have either : X≠0∨K≠0 := by
    by_contra! H
    have b0 : b=0 := by simp [b,H.2,smoothAzimuthSphereForm]
    have r0 : v.1.2=0 := by
      have R := H.1
      change v.1.2-ε*a*A/(2*S)*b=0 at R
      rwa [b0,mul_zero,sub_zero] at R
    have t0 : v.1.1=0 := by rw [clock,r0,mul_zero]
    have n0 : v.2=0 := by
      have R:=H.2
      change (fun i=>v.2 i-(a*v.1.1/A)*actualAxisTangent n i)=0 at R
      simpa [t0] using R
    exact v0 (Prod.ext (Prod.ext t0 r0) n0)
  have k0 : 0≤knNativeSphereEuclideanSquare K := by unfold knNativeSphereEuclideanSquare; positivity
  have m0 : 0≤(a^2*(A/4+S)/S)*b^2 := by positivity
  have bp : 0<S/A := div_pos sp Ap
  refine lt_of_lt_of_le ?_ Lower
  rcases either with LX|LK
  · have P : 0<(S/A)*X^2 := mul_pos bp (sq_pos_of_ne_zero LX)
    linarith only [P,mul_nonneg sp.le k0,m0]
  · have sK : 0<knNativeSphereEuclideanSquare K := by
      by_contra! Q
      have z0 : K 0=0 := by
        by_contra h
        unfold knNativeSphereEuclideanSquare at Q
        linarith only [Q,sq_pos_of_ne_zero h,sq_nonneg (K 1),sq_nonneg (K 2)]
      have z1 : K 1=0 := by
        by_contra h
        unfold knNativeSphereEuclideanSquare at Q
        linarith only [Q,sq_nonneg (K 0),sq_pos_of_ne_zero h,sq_nonneg (K 2)]
      have z2 : K 2=0 := by
        by_contra h
        unfold knNativeSphereEuclideanSquare at Q
        linarith only [Q,sq_nonneg (K 0),sq_nonneg (K 1),sq_pos_of_ne_zero h]
      exact LK (funext (fun i=>by fin_cases i; exacts [z0,z1,z2]))
    linarith only [mul_pos sp sK,mul_nonneg bp.le (sq_nonneg X),m0]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_native_clock_kernel_is_strictly_spacelike
