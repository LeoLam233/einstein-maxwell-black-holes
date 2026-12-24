import TOD2_FORWARD_KN_ACTUAL_THE_REAL_CYLINDER_RADIUS_AND_LOG_POTENTIAL_YIELD_THE_THREE_NORMAL_ELECTRIC_READINGS_IN_ITS_TRUE_POLAR_COORDINATES_M36
import integration_tod3.RecoveryActualRoundAngularChart
import integration_tod3.RecoveryActualDevelopingDifferential

/-! Differentiate the original explicit back chart along every real
polar tangent, keeping the same constant orthogonal frame and center.
The radial coefficient is the true logarithmic derivative rho/N. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000

theorem kn_actual_joint_sphere_partial_is_the_sum_of_the_two_actual_angular_tangents
    (θ φ t p:ℝ):
    HasDerivAt (fun s:ℝ=>actualRoundAngularPoint (θ+s*t) (φ+s*p))
      (t • actualRoundAngularTheta θ φ+p • actualRoundAngularPhi θ φ) 0 := by
  have θd:HasDerivAt (fun s:ℝ=>θ+s*t) t 0:=by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const t).const_add θ
  have φd:HasDerivAt (fun s:ℝ=>φ+s*p) p 0:=by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const p).const_add φ
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (θd.sin.mul φd.cos).congr_deriv ?_
    simp [actualRoundAngularTheta,actualRoundAngularPhi];ring
  · refine (θd.sin.mul φd.sin).congr_deriv ?_
    simp [actualRoundAngularTheta,actualRoundAngularPhi];ring
  · refine θd.cos.congr_deriv ?_
    simp [actualRoundAngularTheta,actualRoundAngularPhi];ring

def knActualDimensionlessConePolarVector (d:ℝ) (y:SpaceModel):SpaceModel:=
  WithLp.toLp 2 (knActualUnitRoundConeRadius d (y 0) • actualRoundAngularPoint (y 1) (y 2))

def knActualDimensionlessPolarVelocity (d:ℝ) (y v:SpaceModel):SpaceModel:=
  WithLp.toLp 2 (knActualUnitRoundConeRadius d (y 0) •
    ((v 0/knActualUnitRoundLapse d (y 0)) • actualRoundAngularPoint (y 1) (y 2)+
      v 1 • actualRoundAngularTheta (y 1) (y 2)+v 2 • actualRoundAngularPhi (y 1) (y 2)))

theorem kn_actual_the_true_cone_chord_with_measured_radius_differentiates_in_every_polar_spatial_direction
    (d:ℝ) (y v:SpaceModel) (d0:0≤d) (rd:d<y 0-1):
    HasDerivAt (fun s:ℝ=>knActualDimensionlessConePolarVector d (y+s • v))
      (knActualDimensionlessPolarVelocity d y v) 0 := by
  let N:=knActualUnitRoundLapse d (y 0)
  let ρ:=knActualUnitRoundConeRadius d (y 0)
  let n:=actualRoundAngularPoint (y 1) (y 2)
  let A:=actualRoundAngularTheta (y 1) (y 2)
  let B:=actualRoundAngularPhi (y 1) (y 2)
  have rd0:HasDerivAt (fun s:ℝ=>y 0+s*v 0) (v 0) 0:=by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (v 0)).const_add (y 0)
  have at0:y 0+(0:ℝ)*v 0=y 0:=by ring
  obtain ⟨_,_,_,rjet⟩:=kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (y 0) d0 rd
  have jet:HasDerivAt (fun s:ℝ=>knActualUnitRoundConeRadius d (y 0+s*v 0)) ((ρ/N)*v 0) 0:=
    by
      have j0:HasDerivAt (knActualUnitRoundConeRadius d) (ρ/N) (y 0+(0:ℝ)*v 0):=by rw [at0];exact rjet
      exact j0.comp 0 rd0
  have ang:=kn_actual_joint_sphere_partial_is_the_sum_of_the_two_actual_angular_tangents (y 1) (y 2) (v 1) (v 2)
  let f:=fun (i:Ix3) (s:ℝ)=>(knActualDimensionlessConePolarVector d (y+s • v)) i
  let j:=fun i:Ix3=>(knActualDimensionlessPolarVelocity d y v) i
  have each (i:Ix3):HasDerivAt (f i) (j i) 0:=by
    have h:=(hasDerivAt_pi.mp ang i)
    refine (jet.mul h).congr_deriv ?_
    change ((ρ/N)*v 0)*actualRoundAngularPoint (y 1+0*v 1) (y 2+0*v 2) i+
      knActualUnitRoundConeRadius d (y 0+0*v 0)*((v 1 • A+v 2 • B) i)=
      ρ*((v 0/N)*n i+v 1*A i+v 2*B i)
    simp only [zero_mul,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    dsimp only [ρ,n]
    ring
  have all:HasDerivAt (fun s:ℝ=>∑i:Ix3,f i s • endUnitAxis i) (∑i:Ix3,j i • endUnitAxis i) 0:=
    HasDerivAt.fun_sum (fun i (_:i∈Finset.univ)=>(each i).smul_const (endUnitAxis i))
  simpa only [f,j,sum_smul_endUnitAxis] using all

theorem kn_actual_original_forward_development_germ_has_the_same_frame_center_and_true_polar_jacobian
    (Y:SpaceModel→SpaceModel) (T:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (c y:SpaceModel) (d:ℝ)
    (ys:DifferentiableAt ℝ Y y) (d0:0≤d) (rd:d<y 0-1)
    (same:Y=ᶠ[𝓝 y](fun z=>c+T (knActualDimensionlessConePolarVector d z))) (v:SpaceModel):
    fderiv ℝ Y y v=T (knActualDimensionlessPolarVelocity d y v) := by
  have line:HasDerivAt (fun s:ℝ=>y+s • v) v 0:=by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have y0:y+(0:ℝ) • v=y:=by simp
  have yl:HasFDerivAt Y (fderiv ℝ Y y) (y+(0:ℝ) • v):=by rw [y0];exact ys.hasFDerivAt
  have left:HasDerivAt (fun s:ℝ=>Y (y+s • v)) (fderiv ℝ Y y v) 0:=yl.comp_hasDerivAt 0 line
  have right:HasDerivAt (fun s:ℝ=>c+T (knActualDimensionlessConePolarVector d (y+s • v)))
      (T (knActualDimensionlessPolarVelocity d y v)) 0:=
    ((T.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0
      (kn_actual_the_true_cone_chord_with_measured_radius_differentiates_in_every_polar_spatial_direction d y v d0 rd)).const_add c
  have eq:(fun s:ℝ=>Y (y+s • v))=ᶠ[𝓝 0](fun s=>c+T (knActualDimensionlessConePolarVector d (y+s • v))):=
    (y0 ▸ line.continuousAt.tendsto).eventually same
  exact left.unique (right.congr_of_eventuallyEq eq)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_forward_development_germ_has_the_same_frame_center_and_true_polar_jacobian
