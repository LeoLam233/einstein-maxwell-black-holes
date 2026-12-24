import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ROUND_DEVELOPMENT_DETERMINES_EVERY_POLAR_SPATIAL_GRAM_SLOT_WITHOUT_AN_ASSUMED_CYLINDER_METRIC_M37

/-! The smooth rank-three differential of the true developed polar
back chart is a conclusion. No invertibility of a formal matrix is
assumed, including in the extreme limit d=0. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000

theorem kn_actual_normalized_original_polar_development_is_differentiable_from_its_true_radial_and_angular_germ
    (Y:SpaceModel→SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (c y:SpaceModel)
    (d:ℝ) (d0:0≤d) (rd:d<y 0-1)
    (reg:Y=ᶠ[𝓝 y](fun v=>c+A (knActualDimensionlessConePolarVector d v))) :
    DifferentiableAt ℝ Y y := by
  let f:=knActualDimensionlessConePolarVector d
  let e:Ix3→SpaceModel→L[ℝ]ℝ:=fun i=>PiLp.proj 2 (fun _:Ix3=>ℝ) i
  have rad:DifferentiableAt ℝ (fun z:SpaceModel=>knActualUnitRoundConeRadius d (z 0)) y:=
    by
      have rr:DifferentiableAt ℝ (knActualUnitRoundConeRadius d) (y 0):=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (y 0) d0 rd).2.2.2.differentiableAt
      have pp:DifferentiableAt ℝ (fun z:SpaceModel=>z 0) y:=(e 0).differentiableAt
      exact rr.comp y pp
  have angle (i:Ix3):DifferentiableAt ℝ (fun z:SpaceModel=>actualRoundAngularPoint (z 1) (z 2) i) y:=by
    fin_cases i
    · exact (e 1).differentiableAt.sin.mul (e 2).differentiableAt.cos
    · exact (e 1).differentiableAt.sin.mul (e 2).differentiableAt.sin
    · exact (e 1).differentiableAt.cos
  have each (i:Ix3):DifferentiableAt ℝ (fun z:SpaceModel=>f z i) y:=rad.mul (angle i)
  have fd:DifferentiableAt ℝ f y:=by
    have h:DifferentiableAt ℝ (fun z:SpaceModel=>∑i:Ix3,(f z i) • endUnitAxis i) y:=by
      apply DifferentiableAt.fun_sum
      intro i _
      exact (each i).smul_const _
    simpa only [sum_smul_endUnitAxis] using h
  apply DifferentiableAt.congr_of_eventuallyEq _ reg
  have dc:DifferentiableAt ℝ (fun _:SpaceModel=>c) y:=differentiableAt_const c
  exact dc.add (A.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp y fd)

theorem kn_actual_on_the_real_off_axis_room_the_original_developed_jacobian_is_injective_and_has_all_geometric_Gram_entries
    (Y:SpaceModel→SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (c y:SpaceModel)
    (d:ℝ) (d0:0≤d) (rd:d<y 0-1) (angle:y 1∈Ioo 0 Real.pi)
    (reg:Y=ᶠ[𝓝 y](fun v=>c+A (knActualDimensionlessConePolarVector d v))) :
    let D:=fderiv ℝ Y y
    let R:=knActualUnitRoundConeRadius d (y 0)
    let N:=knActualUnitRoundLapse d (y 0)
    Injective D ∧ ∀v w:SpaceModel,inner ℝ (D v) (D w)=
      R^2*((v 0/N)*(w 0/N)+v 1*w 1+(Real.sin (y 1))^2*v 2*w 2) := by
  intro D R N
  have ys:=kn_actual_normalized_original_polar_development_is_differentiable_from_its_true_radial_and_angular_germ Y A c y d d0 rd reg
  have np:0<N:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (y 0) d0 rd).1
  have rp:0<R:=div_pos (add_pos (d0.trans_lt rd) np) (actual_round_lapse_scale_positive d)
  have sp:0<Real.sin (y 1):=Real.sin_pos_of_pos_of_lt_pi angle.1 angle.2
  have J (v:SpaceModel):D v=A (knActualDimensionlessPolarVelocity d y v):=
    kn_actual_original_forward_development_germ_has_the_same_frame_center_and_true_polar_jacobian Y A c y d ys d0 rd reg v
  have g (v w:SpaceModel):inner ℝ (D v) (D w)=R^2*((v 0/N)*(w 0/N)+v 1*w 1+(Real.sin (y 1))^2*v 2*w 2):=by
    rw [J,J,A.inner_map_map,kn_actual_the_polar_developing_velocities_have_the_true_radial_and_spherical_Gram]
  refine ⟨?_,g⟩
  intro v w eq
  let t:=v-w
  have dz:D t=0:=by change D (v-w)=0;rw [map_sub,eq,sub_self]
  have h:=g t t
  rw [dz,inner_zero_left] at h
  have z:((t 0/N)*(t 0/N)+t 1*t 1+(Real.sin (y 1))^2*t 2*t 2)=0:=(mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 rp.ne')
  have zero:(t 0/N)^2+(t 1)^2+(Real.sin (y 1)*t 2)^2=0:=by nlinarith only [z]
  have h0:t 0/N=0:=by nlinarith only [zero,sq_nonneg (t 1),sq_nonneg (Real.sin (y 1)*t 2)]
  have h1:t 1=0:=by nlinarith only [zero,sq_nonneg (t 0/N),sq_nonneg (Real.sin (y 1)*t 2)]
  have h2:Real.sin (y 1)*t 2=0:=by nlinarith only [zero,sq_nonneg (t 0/N),sq_nonneg (t 1)]
  have t0:t 0=0:=(div_eq_zero_iff.mp h0).resolve_right np.ne'
  have t2:t 2=0:=(mul_eq_zero.mp h2).resolve_left sp.ne'
  have all:t=0:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> first | exact t0 | exact h1 | exact t2
  exact sub_eq_zero.mp all

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_the_real_off_axis_room_the_original_developed_jacobian_is_injective_and_has_all_geometric_Gram_entries
