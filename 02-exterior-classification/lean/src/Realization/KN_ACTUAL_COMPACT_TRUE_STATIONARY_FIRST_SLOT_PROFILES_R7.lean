
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_INVERSE_ADM_FAR_ROOM_R3
import TOD2_REALIZATION_ACTUAL_COMPACT_DERIVATIVE_PROFILE_SMOOTH_R6
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPATIAL_JETS_RESTRICT_AFFINE_R3
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_COMPACT_METRIC_ALL_AXES_R6

/-! The genuine written derivatives feeding the second form are a
compact q³ mixed jet and a compact q² spatial jet. The chart is the
same native shifted chart on the same affine time cut. -/
namespace EMClassification.KNConverse
open Set Function Filter ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

def knActualCompactMixedRowProfile (P:Parameters) (j:Ix3) (z:ℝ×SpaceModel) : ℝ :=
  knActualShiftedCompactMixedQuadratic P z.1 (WithLp.ofLp z.2) j

def knActualCompactSpaceRowProfile (P:Parameters) (a b:Ix3) (z:ℝ×SpaceModel) : ℝ :=
  knActualShiftedCompactSpatialLinear P z.1 (WithLp.ofLp z.2) a b

def knActualCompactMixedFirstJetProfile (P:Parameters) (j i:Ix3) :=
  actualCompactDifferentiatedProfile (knActualCompactMixedRowProfile P j) 2 (endUnitAxis i)

def knActualCompactSpaceFirstJetProfile (P:Parameters) (a b i:Ix3) :=
  actualCompactDifferentiatedProfile (knActualCompactSpaceRowProfile P a b) 1 (endUnitAxis i)

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_same_compact_stationary_metric_derivatives_exact
    (P:Parameters) (τ:ℝ) (x:SpaceModel) (X:x≠0)
    (Z:originalActualRadiusDirection x∈knActualCompactADMRoom P) (a b i:Ix3) :
    let G:=knActualCompactWrittenMetric P
    let z:=originalActualAffineCartesianTimeSlice τ x
    let p:=originalActualRadiusDirection x
    let q:=actualReciprocalRadius x
    chartPartial (fun y=>G y 0 b.succ) z i.succ=q^3*knActualCompactMixedFirstJetProfile P b i p ∧
    chartPartial (fun y=>G y a.succ b.succ) z i.succ=q^2*knActualCompactSpaceFirstJetProfile P a b i p ∧
    chartPartial (fun y=>G y a.succ b.succ) z 0=0 := by
  intro G z p q
  let U:=knActualFarProfileRoom P
  have Oo : IsOpen U:=(kn_actual_same_BL_compact_profile_has_genuine_far_room P).1
  have Z₀:p∈U:=Z.1.1
  have A : ContDiffAt ℝ ∞ (knActualCompactMixedRowProfile P b) p:=
    ((kn_actual_same_cartesian_compact_profiles_are_smooth P b b).2.contDiffAt (Oo.mem_nhds Z₀))
  have B : ContDiffAt ℝ ∞ (knActualCompactSpaceRowProfile P a b) p:=
    ((kn_actual_same_cartesian_compact_profiles_are_smooth P a b).1.contDiffAt (Oo.mem_nhds Z₀))
  let R:=actualReciprocalRadius
  let H:=originalActualRadiusDirection
  have R₀ : ContDiffAt ℝ ∞ R x:=original_actual_reciprocal_radius_smooth_away_from_zero.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show x∈({0}ᶜ:Set SpaceModel) from X))
  have N₀ : ContDiffAt ℝ ∞ originalActualEuclideanDirection x:=
    actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (show x∈({0}ᶜ:Set SpaceModel) from X))
  have H₀ : ContDiffAt ℝ ∞ H x:=R₀.prodMk N₀
  let V:=fun y:SpaceModel=>R y^2*knActualCompactMixedRowProfile P b (H y)
  let W:=fun y:SpaceModel=>R y^1*knActualCompactSpaceRowProfile P a b (H y)
  let h:=fun y:SpaceModel=>(if a=b then (1:ℝ) else 0)+W y
  have CV : ContDiffAt ℝ ∞ (fun y:SpaceModel=>knActualCompactMixedRowProfile P b (H y)) x:=by
    change ContDiffAt ℝ ∞ ((knActualCompactMixedRowProfile P b)∘H) x
    exact (show ContDiffAt ℝ ∞ (knActualCompactMixedRowProfile P b) (H x) from A).comp x H₀
  have CW : ContDiffAt ℝ ∞ (fun y:SpaceModel=>knActualCompactSpaceRowProfile P a b (H y)) x:=by
    change ContDiffAt ℝ ∞ ((knActualCompactSpaceRowProfile P a b)∘H) x
    exact (show ContDiffAt ℝ ∞ (knActualCompactSpaceRowProfile P a b) (H x) from B).comp x H₀
  have sV : DifferentiableAt ℝ V x:=((R₀.pow 2).mul CV).differentiableAt (by simp)
  have sW : DifferentiableAt ℝ W x:=((R₀.pow 1).mul CW).differentiableAt (by simp)
  have sh : DifferentiableAt ℝ h x:=sW.const_add _
  have readV : (fun y=>G y 0 b.succ)=V∘knActualCartesianSpatialCL:=by
    funext y
    change (actualReciprocalRadius (spatialOf y))^2*knActualCompactMixedRowProfile P b (H (spatialOf y))=_
    rw [←kn_actual_shifted_Cartesian_spatial_projection_is_published y]
    rfl
  have readH : (fun y=>G y a.succ b.succ)=h∘knActualCartesianSpatialCL:=by
    funext y
    change (if a=b then (1:ℝ) else 0)+R (spatialOf y)*knActualCompactSpaceRowProfile P a b (H (spatialOf y))=_
    rw [←kn_actual_shifted_Cartesian_spatial_projection_is_published y]
    simp only [Function.comp_apply,h,W,pow_one]
  have D₀ := kn_actual_stationary_Cartesian_written_derivative_reads_its_same_native_cut V τ x sV
  have D₁ := kn_actual_stationary_Cartesian_written_derivative_reads_its_same_native_cut h τ x sh
  have J:= (sW.hasFDerivAt.const_add (if a=b then (1:ℝ) else 0)).fderiv
  rw [readV,readH]
  refine ⟨(D₀.2 i).trans ?_,(D₁.2 i).trans ?_,D₁.1⟩
  · exact actual_compact_weight_spatial_derivative_exact_next_profile _ 2 x (endUnitAxis i) X (A.differentiableAt (by simp))
  · rw [show fderiv ℝ h x=fderiv ℝ W x from J]
    exact actual_compact_weight_spatial_derivative_exact_next_profile _ 1 x (endUnitAxis i) X (B.differentiableAt (by simp))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_compact_stationary_metric_derivatives_exact
