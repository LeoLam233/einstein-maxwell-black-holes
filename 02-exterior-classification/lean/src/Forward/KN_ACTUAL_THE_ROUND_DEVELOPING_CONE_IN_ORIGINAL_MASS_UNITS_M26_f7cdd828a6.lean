import TOD2_FORWARD_KN_ACTUAL_DIMENSIONFUL_PARAMETERS_AND_GLOBAL_BL_RADIUS_FROM_THE_ORIGINAL_ROUND_CONE_M26
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Construct the physical developing-to-Cartesian radial coordinate
and its inverse, on the proper original open regions. Neither map
needs any extension through a degenerate or nondegenerate horizon. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def knActualDimensionalConeR (M k d r:ℝ):ℝ:=M*knActualRoundConeRadialP d (k*r)
def knActualDevelopedFromDimensionalR (M k d s:ℝ):ℝ:=(s/M+Real.sqrt ((s/M)^2-d^2))/k

theorem kn_actual_original_developing_and_BL_radial_coordinates_cover_both_whole_intervals_smoothly
    (M k d:ℝ) (m:0<M) (kp:0<k) (d0:0≤d) :
    let R:=knActualDimensionalConeR M k d
    let S:=knActualDevelopedFromDimensionalR M k d
    (∀r,d/k<r→M*d<R r ∧ S (R r)=r ∧ ContDiffAt ℝ ∞ R r) ∧
      ∀s,M*d<s→d/k<S s ∧ R (S s)=s ∧ ContDiffAt ℝ ∞ S s := by
  intro R S
  constructor
  · intro r hr
    have kr:d<k*r:=by simpa only [mul_comm] using (div_lt_iff₀ kp).mp hr
    let p:=knActualRoundConeRadialP d (k*r)
    let n:=knActualRoundConeRadialN d (k*r)
    obtain ⟨dp,np,ss,_,sn⟩:=kn_actual_cone_radial_p_and_actual_lapse_are_the_same_positive_inverse_roots d (k*r) d0 kr
    refine ⟨mul_lt_mul_of_pos_left dp m,?_,?_⟩
    · change ((M*p)/M+Real.sqrt (((M*p)/M)^2-d^2))/k=r
      have h:(M*p)/M=p:=by field_simp
      rw [h,sn,ss];field_simp
    · have nz:k*r≠0:=(d0.trans_lt kr).ne'
      have dkr:ContDiffAt ℝ ∞ (fun y:ℝ=>k*y) r:=contDiffAt_const.mul contDiffAt_id
      exact contDiffAt_const.mul ((dkr.add (contDiffAt_const.div dkr nz)).div_const 2)
  · intro s hs
    let p:=s/M
    let n:=Real.sqrt (p^2-d^2)
    have pd:d<p:=(lt_div_iff₀ m).mpr (by simpa only [mul_comm] using hs)
    have p0:0<p:=d0.trans_lt pd
    have h:p^2-d^2>0:=by nlinarith only [sq_pos_of_pos (sub_pos.mpr pd),mul_nonneg d0 (sub_nonneg.mpr pd.le)]
    have n0:0<n:=Real.sqrt_pos.mpr h
    have eq:p^2-n^2=d^2:=by rw [show n^2=p^2-d^2 from Real.sq_sqrt h.le];ring
    obtain ⟨_,val,_⟩:=kn_actual_positive_lapse_equation_determines_the_unique_global_round_BL_radial_label d p n d0 p0 n0 eq
    refine ⟨(div_lt_div_iff_of_pos_right kp).mpr (pd.trans (lt_add_of_pos_right p n0)),?_,?_⟩
    · change M*knActualRoundConeRadialP d (k*((p+n)/k))=s
      rw [show k*((p+n)/k)=p+n by field_simp,←val]
      unfold p
      field_simp
    · have e:ContDiffAt ℝ ∞ (fun y:ℝ=>y/M) s:=contDiffAt_id.div_const M
      exact (e.add (((e.pow 2).sub contDiffAt_const).sqrt h.ne')).div_const k

def knActualPhysicalRadialMap (R:ℝ→ℝ) (x:SpaceModel):SpaceModel:=(R ‖x‖/‖x‖) • x

theorem kn_actual_the_true_round_cone_supplies_global_smooth_cartesian_maps_in_every_direction
    (M k d:ℝ) (m:0<M) (kp:0<k) (d0:0≤d) :
    let R:=knActualDimensionalConeR M k d
    let S:=knActualDevelopedFromDimensionalR M k d
    let f:=knActualPhysicalRadialMap R
    let g:=knActualPhysicalRadialMap S
    (∀x:SpaceModel,d/k<‖x‖→M*d<‖f x‖ ∧ ‖f x‖=R ‖x‖ ∧ g (f x)=x ∧ ContDiffAt ℝ ∞ f x) ∧
      ∀y:SpaceModel,M*d<‖y‖→d/k<‖g y‖ ∧ ‖g y‖=S ‖y‖ ∧ f (g y)=y ∧ ContDiffAt ℝ ∞ g y := by
  intro R S f g
  obtain ⟨fR,gS⟩:=kn_actual_original_developing_and_BL_radial_coordinates_cover_both_whole_intervals_smoothly M k d m kp d0
  have rule (T U:ℝ→ℝ) (z:SpaceModel) (z0:0<‖z‖) (q0:0<T ‖z‖) (inv:U (T ‖z‖)=‖z‖)
      (st:ContDiffAt ℝ ∞ T ‖z‖):
      ‖knActualPhysicalRadialMap T z‖=T ‖z‖ ∧ knActualPhysicalRadialMap U (knActualPhysicalRadialMap T z)=z ∧
        ContDiffAt ℝ ∞ (knActualPhysicalRadialMap T) z:=by
    have norm:‖knActualPhysicalRadialMap T z‖=T ‖z‖:=by
      rw [knActualPhysicalRadialMap,norm_smul,Real.norm_of_nonneg (div_nonneg q0.le z0.le),div_mul_cancel₀ _ z0.ne']
    have nd:ContDiffAt ℝ ∞ (fun y:SpaceModel=>‖y‖) z:=contDiffAt_norm ℝ (norm_pos_iff.mp z0)
    refine ⟨norm,?_,((st.comp z nd).div nd z0.ne').smul contDiffAt_id⟩
    change (U ‖knActualPhysicalRadialMap T z‖/‖knActualPhysicalRadialMap T z‖) • ((T ‖z‖/‖z‖) • z)=z
    rw [norm,inv,smul_smul,show ‖z‖/T ‖z‖*(T ‖z‖/‖z‖)=1 by field_simp,one_smul]
  constructor
  · intro x hx
    obtain ⟨f0,inv,sm⟩:=fR ‖x‖ hx
    obtain ⟨n,i,c⟩:=rule R S x ((div_nonneg d0 kp.le).trans_lt hx) ((mul_nonneg m.le d0).trans_lt f0) inv sm
    exact ⟨n.symm ▸ f0,n,i,c⟩
  · intro y hy
    obtain ⟨s0,inv,sm⟩:=gS ‖y‖ hy
    obtain ⟨n,i,c⟩:=rule S R y ((mul_nonneg m.le d0).trans_lt hy) ((div_nonneg d0 kp.le).trans_lt s0) inv sm
    exact ⟨n.symm ▸ s0,n,i,c⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_developing_and_BL_radial_coordinates_cover_both_whole_intervals_smoothly
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_round_cone_supplies_global_smooth_cartesian_maps_in_every_direction
