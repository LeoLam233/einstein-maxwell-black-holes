import TOD2_REALIZATION_KN_ACTUAL_SPHERE_AXIS_FORM_R3

/-! C30R L5499–5502 and L5539–5549. Same physical metric and
potential in smooth spherical coordinates not using dφ at a pole.
Collar coefficients divide by sig, never by Δ. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

abbrev KNModelVelocity := (ℝ×ℝ)×(Fin 3→ℝ)

def wholeSphereSigma (A a:ℝ) (n:Fin 3→ℝ) : ℝ := A-a^2*(1-(n 2)^2)

def wholeSphereKNeta (a:ℝ) (n:Fin 3→ℝ) (v:KNModelVelocity) : ℝ :=
  v.1.1-a*smoothAzimuthSphereForm n v.2

def wholeSphereKNAngularPart (A a:ℝ) (n:Fin 3→ℝ) (v w:KNModelVelocity) : ℝ :=
  let sig := wholeSphereSigma A a n
  let V := smoothAzimuthSphereForm n v.2
  let W := smoothAzimuthSphereForm n w.2
  sig*(v.2 0*w.2 0+v.2 1*w.2 1+v.2 2*w.2 2)
    +a^2*(A+sig)/sig*V*W
    -a*A/sig*(v.1.1*W+w.1.1*V)
    +a^2*(1-(n 2)^2)/sig*v.1.1*w.1.1

def wholeSphereKNExteriorMetric (A a Δ:ℝ) (n:Fin 3→ℝ) (v w:KNModelVelocity) : ℝ :=
  let sig := wholeSphereSigma A a n
  (-Δ)/sig*wholeSphereKNeta a n v*wholeSphereKNeta a n w+
    sig/Δ*v.1.2*w.1.2+wholeSphereKNAngularPart A a n v w

def wholeSphereKNSignedCollarMetric (A a Δ sign:ℝ)
    (n:Fin 3→ℝ) (v w:KNModelVelocity) : ℝ :=
  let sig := wholeSphereSigma A a n
  (-Δ)/sig*wholeSphereKNeta a n v*wholeSphereKNeta a n w+
    sign*(wholeSphereKNeta a n v*w.1.2+wholeSphereKNeta a n w*v.1.2)+
    wholeSphereKNAngularPart A a n v w

def wholeSphereKNPotential (A a r Q:ℝ) (n:Fin 3→ℝ) (v:KNModelVelocity) : ℝ :=
  -Q*r/wholeSphereSigma A a n*wholeSphereKNeta a n v

theorem kn_whole_sphere_angular_is_actual_polar
    (A a θ φ dt dr dθ dφ:ℝ)
    (h:wholeSphereSigma A a (originalSpherePoint θ φ)≠0) :
    let n := originalSpherePoint θ φ
    let v := ((dt,dr),originalSphereVelocity θ φ dθ dφ)
    let S := wholeSphereSigma A a n
    wholeSphereKNAngularPart A a n v v =
      S*dθ^2+(Real.sin θ)^2/S*(A*dφ-a*dt)^2 := by
  dsimp only
  unfold wholeSphereKNAngularPart
  dsimp only
  rw [kn_actual_axis_azimuth_is_sphere_polynomial_form]
  have dot := kn_actual_axis_sphere_metric_is_cartesian θ φ dθ dφ
  simp only [pow_two] at dot
  rw [dot]
  have p : 1-originalSpherePoint θ φ 2^2=(Real.sin θ)^2 := by
    change 1-(Real.cos θ)^2=(Real.sin θ)^2
    linarith only [Real.sin_sq_add_cos_sq θ]
  have s : wholeSphereSigma A a (originalSpherePoint θ φ)=A-a^2*(Real.sin θ)^2 := by
    unfold wholeSphereSigma
    rw [p]
  rw [p,s]
  rw [s] at h
  field_simp [h]; ring

theorem kn_whole_sphere_eta_and_potential_are_actual_polar (A a r Q θ φ dt dr dθ dφ:ℝ) :
    let n := originalSpherePoint θ φ
    let v := ((dt,dr),originalSphereVelocity θ φ dθ dφ)
    wholeSphereKNeta a n v=dt-a*(Real.sin θ)^2*dφ ∧
    wholeSphereKNPotential A a r Q n v=
      -Q*r/wholeSphereSigma A a n*(dt-a*(Real.sin θ)^2*dφ) := by
  dsimp only
  simp [wholeSphereKNPotential,wholeSphereKNeta,kn_actual_axis_azimuth_is_sphere_polynomial_form,mul_assoc]

theorem kn_whole_sphere_collar_metric_at_axis
    (A a Δ ε:ℝ) (n:Fin 3→ℝ) (v w:KNModelVelocity)
    (x:n 0=0) (y:n 1=0) (z:(n 2)^2=1) :
    wholeSphereKNSignedCollarMetric A a Δ ε n v w=
      -Δ/A*v.1.1*w.1.1+ε*(v.1.1*w.1.2+w.1.1*v.1.2)+
      A*(v.2 0*w.2 0+v.2 1*w.2 1+v.2 2*w.2 2) := by
  simp [wholeSphereKNSignedCollarMetric,wholeSphereKNAngularPart,wholeSphereKNeta,
    wholeSphereSigma,smoothAzimuthSphereForm,x,y,z]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_whole_sphere_angular_is_actual_polar
#print axioms EMClassification.KNConverse.kn_whole_sphere_eta_and_potential_are_actual_polar
#print axioms EMClassification.KNConverse.kn_whole_sphere_collar_metric_at_axis
