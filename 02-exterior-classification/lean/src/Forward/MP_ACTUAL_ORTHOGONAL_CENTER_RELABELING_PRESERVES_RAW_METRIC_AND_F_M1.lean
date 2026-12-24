import TOD2_REALIZATION_MP_ACTUAL_SPATIAL_AND_TRUE_STATIONARY_ORBIT_ENDS_R4
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal remarking of the Euclidean development with the actual
labeled masses and metric/closed electric form in C30R's original
parameter definitions. Both determinant components are allowed here;
the Hodge of the electric form is handled with the determinant sign. -/
namespace EMClassification.MPCenters
open Set Function Topology
open scoped ContDiff Topology BigOperators RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
variable {k:ℕ}

def mpActualOrthogonalSpatialRelabeling (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) : Spatial≃L[ℝ]Spatial :=
  (mpOriginalFullSpatialCLE.trans A.toContinuousLinearEquiv).trans mpOriginalFullSpatialCLE.symm

def mpActualOrthogonallyRelabeledConfiguration (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) : MPCenters k where
  center i:=mpActualOrthogonalSpatialRelabeling A (P.center i)
  mass:=P.mass
  mass_pos:=P.mass_pos
  distinct:=(mpActualOrthogonalSpatialRelabeling A).injective.comp (fun _ _ e=>P.distinct e)

def mpActualTransportExteriorPosition (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (x:P.Exterior) :
    (P.mpActualOrthogonallyRelabeledConfiguration A).Exterior :=
  ⟨mpActualOrthogonalSpatialRelabeling A x.val,fun i e=>x.property i ((mpActualOrthogonalSpatialRelabeling A).injective e)⟩

theorem mp_actual_public_spatial_pair_is_the_real_native_inner_product (x y:Spatial) :
    spatialDot x y=inner ℝ (WithLp.toLp 2 x:SpaceModel) (WithLp.toLp 2 y:SpaceModel) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _=>(Real.inner_apply (x i) (y i)).symm)

theorem mp_actual_orthogonal_spatial_change_preserves_the_same_published_dot_product
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (x y:Spatial) :
    spatialDot (mpActualOrthogonalSpatialRelabeling A x) (mpActualOrthogonalSpatialRelabeling A y)=spatialDot x y := by
  rw [mp_actual_public_spatial_pair_is_the_real_native_inner_product,mp_actual_public_spatial_pair_is_the_real_native_inner_product]
  exact A.inner_map_map (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem mp_actual_rotated_configuration_has_the_same_H_and_full_dH
    (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (x:P.Exterior) :
    let Q:=P.mpActualOrthogonallyRelabeledConfiguration A
    let w:=P.mpActualTransportExteriorPosition A x
    let R:=mpActualOrthogonalSpatialRelabeling A
    Q.H w=P.H x ∧ ∀v:Spatial,Q.dH w (R v)=P.dH x v := by
  intro Q w R
  have diff (i:Fin k):w.val-Q.center i=R (x.val-P.center i):=(R.map_sub _ _).symm
  have d (y v:Spatial):spatialDot (R y) (R v)=spatialDot y v:=
    mp_actual_orthogonal_spatial_change_preserves_the_same_published_dot_product A y v
  constructor
  · unfold H
    apply congrArg (fun a:ℝ=>1+a)
    exact Finset.sum_congr rfl fun i _=>by rw [diff,d];rfl
  · intro v
    unfold dH
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun i _=>by rw [diff,d,d];rfl

theorem mp_actual_orthogonal_remarking_preserves_g_and_original_electric_two_form
    (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (x:ℝ×P.Exterior) (v w:ℝ×Spatial) :
    let Q:=P.mpActualOrthogonallyRelabeledConfiguration A
    let y:=P.mpActualTransportExteriorPosition A x.2
    let R:=mpActualOrthogonalSpatialRelabeling A
    Q.metric (x.1,y) (v.1,R v.2) (w.1,R w.2)=P.metric x v w ∧
    Q.maxwell y (v.1,R v.2) (w.1,R w.2)=P.maxwell x.2 v w := by
  intro Q y R
  obtain ⟨pot,grad⟩:=P.mp_actual_rotated_configuration_has_the_same_H_and_full_dH A x.2
  constructor
  · change -(Q.H y)^(-2:ℤ)*v.1*w.1+(Q.H y)^2*spatialDot (R v.2) (R w.2)=_
    rw [pot,mp_actual_orthogonal_spatial_change_preserves_the_same_published_dot_product]
    rfl
  · change -(Q.H y)^(-2:ℤ)*(Q.dH y (R v.2)*w.1-Q.dH y (R w.2)*v.1)=_
    rw [pot,grad,grad]
    rfl

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_rotated_configuration_has_the_same_H_and_full_dH
#print axioms EMClassification.MPCenters.mp_actual_orthogonal_remarking_preserves_g_and_original_electric_two_form
