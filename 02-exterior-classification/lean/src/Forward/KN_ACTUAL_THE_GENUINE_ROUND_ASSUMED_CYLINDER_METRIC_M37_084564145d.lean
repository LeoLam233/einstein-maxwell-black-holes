import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ROTATED_SPHERE_AND_RADIAL_CONE_MAP_HAVE_THE_REQUIRED_DERIVATIVE_ON_EVERY_PHYSICAL_POLAR_CHORD_M37
import integration_tod3.RecoveryActualUnmarkedDevelopmentReadsOriginalMetric

/-! The measured spatial Gram is recovered from the differentiable
original polar back chart and its actual developed cone, retaining
the chosen spatial handedness. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

theorem kn_actual_the_polar_developing_velocities_have_the_true_radial_and_spherical_Gram
    (d:ℝ) (y v w:SpaceModel):
    let ρ:=knActualUnitRoundConeRadius d (y 0)
    let N:=knActualUnitRoundLapse d (y 0)
    inner ℝ (knActualDimensionlessPolarVelocity d y v) (knActualDimensionlessPolarVelocity d y w)=
      ρ^2*((v 0/N)*(w 0/N)+v 1*w 1+(Real.sin (y 1))^2*v 2*w 2) := by
  intro ρ N
  let n:=actualRoundAngularPoint (y 1) (y 2)
  let A:=actualRoundAngularTheta (y 1) (y 2)
  let B:=actualRoundAngularPhi (y 1) (y 2)
  have comm (a b:Tangent):dot3 a b=dot3 b a:=by unfold dot3;ring
  have addL (a b c:Tangent):dot3 (a+b) c=dot3 a c+dot3 b c:=by simp only [dot3,Pi.add_apply];ring
  have addR (a b c:Tangent):dot3 a (b+c)=dot3 a b+dot3 a c:=by simp only [dot3,Pi.add_apply];ring
  have smulL (t:ℝ) (a b:Tangent):dot3 (t • a) b=t*dot3 a b:=by simp only [dot3,Pi.smul_apply,smul_eq_mul];ring
  have smulR (t:ℝ) (a b:Tangent):dot3 a (t • b)=t*dot3 a b:=by simp only [dot3,Pi.smul_apply,smul_eq_mul];ring
  obtain ⟨h0,h1,h2,ab,na,nb⟩:=actual_round_angular_metric_all_slots (y 1) (y 2)
  have nn:dot3 n n=1:=h0
  have aa:dot3 A A=1:=h1
  have bb:dot3 B B=(Real.sin (y 1))^2:=h2
  have ab':dot3 A B=0:=ab
  have ba':dot3 B A=0:=(comm _ _).trans ab
  have na':dot3 n A=0:=na
  have an':dot3 A n=0:=(comm _ _).trans na
  have nb':dot3 n B=0:=nb
  have bn':dot3 B n=0:=(comm _ _).trans nb
  have eu (x z:SpaceModel):inner ℝ x z=dot3 x.ofLp z.ofLp:=by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    change z 0*x 0+z 1*x 1+z 2*x 2=x 0*z 0+x 1*z 1+x 2*z 2
    ring
  rw [eu]
  change dot3 (ρ • ((v 0/N) • n+v 1 • A+v 2 • B)) (ρ • ((w 0/N) • n+w 1 • A+w 2 • B))=_
  simp only [addL,addR,smulL,smulR,nn,aa,bb,ab',ba',na',an',nb',bn']
  ring

theorem kn_actual_the_real_spatial_metric_in_the_source_normalized_round_chart_is_computed_from_the_one_developing_Gram
    (Y:SpaceModel→SpaceModel) (T:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (c y:SpaceModel) (h:SpinRealMatrix) (d:ℝ)
    (ys:DifferentiableAt ℝ Y y) (d0:0≤d) (rd:d<y 0-1)
    (same:Y=ᶠ[𝓝 y](fun z=>c+T (knActualDimensionlessConePolarVector d z)))
    (gram:∀v w,inner ℝ (fderiv ℝ Y y v) (fderiv ℝ Y y w)=
      (knActualUnitRoundConeRadius d (y 0))^2*endMatrixPair h v w):
    let N:=knActualUnitRoundLapse d (y 0)
    ∀v w:SpaceModel,endMatrixPair h v w=(v 0/N)*(w 0/N)+v 1*w 1+(Real.sin (y 1))^2*v 2*w 2 := by
  intro N v w
  have N0:0<N:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (y 0) d0 rd).1
  have r0:0<knActualUnitRoundConeRadius d (y 0):=div_pos (add_pos (d0.trans_lt rd) N0) (actual_round_lapse_scale_positive d)
  have J:=kn_actual_original_forward_development_germ_has_the_same_frame_center_and_true_polar_jacobian Y T c y d ys d0 rd same
  have H:=gram v w
  rw [J v,J w,T.inner_map_map,kn_actual_the_polar_developing_velocities_have_the_true_radial_and_spherical_Gram] at H
  exact mul_left_cancel₀ (pow_ne_zero 2 r0.ne') H.symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_spatial_metric_in_the_source_normalized_round_chart_is_computed_from_the_one_developing_Gram
