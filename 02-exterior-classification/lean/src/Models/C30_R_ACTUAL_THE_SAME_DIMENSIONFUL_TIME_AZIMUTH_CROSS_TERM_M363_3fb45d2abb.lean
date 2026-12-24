import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ROUND_DEVELOPMENT_DETERMINES_EVERY_POLAR_SPATIAL_GRAM_SLOT_WITHOUT_AN_ASSUMED_CYLINDER_METRIC_M37
import integration_tod3.RecoveryActualRoundFieldRecognition

/-! The raw polar coordinate differential has radial scale M·k, whereas the stationary time component has scale M.  Keeping both in the same map shows that all ten physical coefficients, including the time-azimuth entry, are the rotating cylindrical normal form, with angular velocity a=M·speed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry KNConverse Inverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_one_angular_Kerr_shift_true_spatial_mass_Gram_and_original_Killing_norm_recover_every_component_of_the_transformed_four_metric_in_the_same_mass_normalized_polar_differential
    (g:ChartBilinear) (T:E) (sp:SpaceModel→L[ℝ]E)
    (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (X y:SpaceModel) (M k a d β:ℝ)
    (mp:0<M) (kp:0<k) (dn:0≤d) (rd:d<y 0-1) (par:d^2+a^2+β^2=1):
    let N:=knActualUnitRoundLapse d (y 0)
    let rad:=knActualUnitRoundConeRadius d (y 0)
    let l:=M*k
    let ρ:=l*rad
    let θ:=y 1
    let φ:=y 2
    let L:=fun v:SpaceModel=>l • R (knActualDimensionlessPolarVelocity d y v)
    let V:=fun u:Inverse.V4=>WithLp.toLp 2 (![u 1,u 2,u 3]:Tangent)
    let J:=fun u:Inverse.V4=>(M*u 0) • T+sp (L (V u))
    (∀v w:SpaceModel,g (sp v) (sp w)=(M^2/ρ^2)*inner ℝ v w) →
    (∀v:SpaceModel,g T (sp v)=(M^2/ρ^2)*inner ℝ X v) →
    (∀v:SpaceModel,g (sp v) T=g T (sp v)) →
    (M • X=ρ • R (WithLp.toLp 2 ((-a) • actualRoundAngularPhi θ φ))) →
    g T T=1-(y 0-1)^2-(-a*Real.cos θ)^2-β^2 →
      ∀u v:Inverse.V4,g (J u) (J v)=M^2*
        (-(N^2)*u 0*v 0+(u 1/N)*(v 1/N)+dot3 (actualRoundCylAngularVelocity a θ φ u) (actualRoundCylAngularVelocity a θ φ v)):=by
  intro N rad l ρ θ φ L V J gram mix sym rot tt u v
  let S:SpaceModel:=WithLp.toLp 2 (![0,0,-a]:Tangent)
  have np:0<N:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (y 0) dn rd).1
  have rp:0<rad:=div_pos (add_pos (dn.trans_lt rd) np) (actual_round_lapse_scale_positive d)
  have lp:0<l:=mul_pos mp kp
  have g₃(z w:SpaceModel):g (sp (L z)) (sp (L w))=M^2*((z 0/N)*(w 0/N)+z 1*w 1+(Real.sin θ)^2*z 2*w 2):=by
    rw [gram]
    change (M^2/(l*rad)^2)*inner ℝ (l • R (knActualDimensionlessPolarVelocity d y z)) (l • R (knActualDimensionlessPolarVelocity d y w))=_
    rw [real_inner_smul_left,real_inner_smul_right,R.inner_map_map,kn_actual_the_polar_developing_velocities_have_the_true_radial_and_spherical_Gram]
    change M^2/(l*rad)^2*(l*(l*(rad^2*((z 0/N)*(w 0/N)+z 1*w 1+Real.sin θ^2*z 2*w 2))))=_
    field_simp [lp.ne',rp.ne']
  have az:knActualDimensionlessPolarVelocity d y S=rad • WithLp.toLp 2 ((-a) • actualRoundAngularPhi θ φ):=by
    ext i
    change rad*((0/N)*actualRoundAngularPoint θ φ i+0*actualRoundAngularTheta θ φ i+(-a)*actualRoundAngularPhi θ φ i)=rad*((-a)*actualRoundAngularPhi θ φ i)
    ring
  have genuine:L S=M • X:=by
    change l • R (knActualDimensionlessPolarVelocity d y S)=M • X
    rw [az,map_smul,smul_smul,rot]
  have mixed(w:SpaceModel):M*g T (sp (L w))=M^2*(-a)*(Real.sin θ)^2*w 2:=by
    have val:M*g T (sp (L w))=g (sp (L S)) (sp (L w)):=by
      rw [mix,gram,genuine,real_inner_smul_left]
      ring
    rw [val,g₃]
    change M^2*((0/N)*(w 0/N)+0*w 1+Real.sin θ^2*(-a)*w 2)=_
    ring
  have Nsq:N^2=(y 0-1)^2-d^2:=Real.sq_sqrt (by nlinarith only [mul_pos (sub_pos.mpr rd) (add_pos_of_pos_of_nonneg (dn.trans_lt rd) dn)] : 0≤(y 0-1)^2-d^2)
  have stationary:g T T= -N^2+a^2*(Real.sin θ)^2:=by
    rw [tt,Nsq]
    linear_combination -par-a^2*(Real.sin_sq_add_cos_sq θ)
  calc
    g (J u) (J v)=(M*u 0)*(M*v 0)*g T T+u 0*(M*g T (sp (L (V v))))+v 0*(M*g T (sp (L (V u))))+g (sp (L (V u))) (sp (L (V v))):=by
      change g ((M*u 0) • T+sp (L (V u))) ((M*v 0) • T+sp (L (V v)))=_
      simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,sym]
      ring
    _=M^2* (-(N^2)*u 0*v 0+(u 1/N)*(v 1/N)+dot3 (actualRoundCylAngularVelocity a θ φ u) (actualRoundCylAngularVelocity a θ φ v)):=by
      rw [stationary,mixed,mixed,g₃,actual_round_angular_velocity_pair]
      change (M*u 0)*(M*v 0)*(-N^2+a^2*Real.sin θ^2)+u 0*(M^2*(-a)*Real.sin θ^2*v 3)+v 0*(M^2*(-a)*Real.sin θ^2*u 3)+M^2*((u 1/N)*(v 1/N)+u 2*v 2+Real.sin θ^2*u 3*v 3)=_
      ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_angular_Kerr_shift_true_spatial_mass_Gram_and_original_Killing_norm_recover_every_component_of_the_transformed_four_metric_in_the_same_mass_normalized_polar_differential
