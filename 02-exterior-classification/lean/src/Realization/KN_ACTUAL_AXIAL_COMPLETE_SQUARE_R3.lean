import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5
import TOD2_REALIZATION_KN_ACTUAL_SPHERE_AXIS_FORM_R3

/-! C30R §9.1: coordinate invariant optical square on the actual sphere
embedded in R³. Unlike the polar formula, every term is defined at the
axis, and the positive remainder need not divide by sin(θ). -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false
local notation "S" => (Fin 3→ℝ)

def actualSphereSquare (v:S) : ℝ := (v 0)^2+(v 1)^2+(v 2)^2
def actualAxisSquare (n:S) : ℝ := (n 0)^2+(n 1)^2
def actualAxisTangent (n:S) : S := ![-n 1,n 0,0]

def actualAzimuthSurplus (P:Parameters) (r s:ℝ) : ℝ :=
  P.spin^2*(2*radialA P r-radialDelta P r-P.spin^2*s)

def actualKNAmbientSphereSquare
    (P:Parameters) (r dt dr:ℝ) (n v:S) : ℝ :=
  let s := actualAxisSquare n
  let α := smoothAzimuthSphereForm n v
  let sigm := sigma P r s
  (-radialDelta P r+P.spin^2*s)/sigm*dt^2
    -2*P.spin*(radialA P r-radialDelta P r)/sigm*α*dt
    +sigm/radialDelta P r*dr^2 + sigm*actualSphereSquare v
    +actualAzimuthSurplus P r s/sigm*α^2

theorem kn_actual_axis_square_polar_readback
    (P:Parameters) (r θ φ dt dr dθ dφ:ℝ)
    (hr:outer P<r) :
    actualKNAmbientSphereSquare P r dt dr (originalSpherePoint θ φ)
      (originalSphereVelocity θ φ dθ dφ)=
      blPhysicalSquare P r ((Real.sin θ)^2) dt dr dθ dφ := by
  have hsread : actualAxisSquare (originalSpherePoint θ φ)=(Real.sin θ)^2 := by
    simp [actualAxisSquare,originalSpherePoint]
    linear_combination (Real.sin θ)^2*Real.sin_sq_add_cos_sq φ
  have hs₁ : (Real.sin θ)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  obtain ⟨r0,d0,sp,_,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r _ hr (sq_nonneg _) hs₁
  have hsigm := (sq_pos_of_pos r0).trans_le sp
  unfold actualKNAmbientSphereSquare
  rw [hsread,kn_actual_axis_azimuth_is_sphere_polynomial_form]
  rw [show actualSphereSquare (originalSphereVelocity θ φ dθ dφ)=_ from
    kn_actual_axis_sphere_metric_is_cartesian θ φ dθ dφ]
  unfold actualAzimuthSurplus blPhysicalSquare
  field_simp [hsigm.ne',d0.ne']
  unfold sigma
  ring

theorem kn_actual_axial_completed_without_pole_division
    (P:Parameters) (r dt dr:ℝ) (n v:S) (h:actualSphereSquare n=1) (hr:outer P<r) :
    let s := actualAxisSquare n
    let B := azimuthB P r s
    let sigm := sigma P r s
    let del := radialDelta P r
    let ωdt := horizonShift P r s*dt
    sigm*actualKNAmbientSphereSquare P r dt dr n v=
      -del*sigm^2/B*dt^2+sigm^2/del*dr^2+
      sigm^2*actualSphereSquare (fun i=>v i-ωdt*actualAxisTangent n i)+
      actualAzimuthSurplus P r s*(smoothAzimuthSphereForm n v-ωdt*s)^2 := by
  dsimp only
  let s := actualAxisSquare n
  have h₀ : 0≤s := by unfold s actualAxisSquare;positivity
  have h₁ : s≤1 := by unfold s actualAxisSquare; unfold actualSphereSquare at h; nlinarith only [h,sq_nonneg (n 2)]
  obtain ⟨r0,d0,sp,bp,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr h₀ h₁
  have S0 := (sq_pos_of_pos r0).trans_le sp
  have B0 := (pow_pos r0 4).trans_le bp
  have ax (k:ℝ) :
      actualSphereSquare (fun i=>v i-k*actualAxisTangent n i)=
      actualSphereSquare v-2*k*smoothAzimuthSphereForm n v+k^2*actualAxisSquare n := by
    simp [actualSphereSquare,actualAxisTangent,smoothAzimuthSphereForm,actualAxisSquare]
    ring
  rw [ax]
  unfold actualKNAmbientSphereSquare horizonShift
  dsimp only
  have hS : sigma P r (actualAxisSquare n)≠0 := S0.ne'
  have hB : azimuthB P r (actualAxisSquare n)≠0 := B0.ne'
  field_simp [hS,hB,d0.ne']
  unfold actualAzimuthSurplus azimuthB sigma
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_axis_square_polar_readback
#print axioms EMClassification.KNConverse.kn_actual_axial_completed_without_pole_division
