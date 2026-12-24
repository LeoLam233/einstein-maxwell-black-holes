import TOD2_REALIZATION_KN_ACTUAL_RADIAL_SHEAR_TRUE_DERIVATIVE_ROWS_R2
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_SIGNED_TRANSITION_SMOOTH
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_AND_FARADAY
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6

/-! The genuine differential of the original overlap is the all-pole
axial rotation followed by its exact signed radial shear. To identify
the five slots, use one actual curve realizing the arbitrary tangent. -/
namespace EMClassification.KNConverse
open Set Filter Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
local notation "K" => KNModelVelocity

theorem kn_actual_original_native_overlap_tangent_is_same_rotation_and_principal_shear
    (P:Parameters) (ε lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
    let U:=knSignedOpenRadial lo hi
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ x∈e.source,∀u:TVec x,
      let r:=x.2.1.val
      let φ:= -ε*originalKNExteriorAzimuthCorrection P r
      let n':=knActualAxialRotation φ x.2.2.val
      let w:=knActualNativeOpenVelocity U x u
      (e x).2.1.val=r∧(e x).2.2.val=n'∧
      knActualNativeBLVelocity P (e x) (mfderiv STModel STModel e x u)=
        knNativeRotateVelocity φ w+((-ε/radialDelta P r)*w.1.2) •
          knNativeSameRadialShearDirection P.spin r n' := by
  let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
  let U:=knSignedOpenRadial lo hi
  let I:=modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold I ∞ (KNTrueOpenProduct U):=kn_actual_original_carrier_smooth U
  let _ : IsManifold STModel ∞ (KNTrueOpenProduct U):=
    actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P):=kn_actual_original_exterior_has_published_four_axis_manifold P
  let _ : IsManifold I ∞ (KNSignedCollarCarrier lo hi):=kn_actual_signed_carrier_manifold lo hi
  let _ : IsManifold STModel ∞ (KNSignedCollarCarrier lo hi):=
    actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀ x∈e.source,∀u:TVec x,_
  intro x hx u
  let r:=x.2.1.val
  let φ:= -ε*originalKNExteriorAzimuthCorrection P r
  let n':=knActualAxialRotation φ x.2.2.val
  let w:=knActualNativeOpenVelocity U x u
  let y:=e x
  let B:K:=knNativeRotateVelocity φ w+((-ε/radialDelta P r)*w.1.2) •
    knNativeSameRadialShearDirection P.spin r n'
  have R0:outer P<r:=hx
  have Hr (p:KNSignedCollarCarrier lo hi) (hp:p∈e.source) :
      (e p).2.1.val=p.2.1.val := by
    change outer P<p.2.1.val at hp
    simp [e,knOriginalSphericalCollarTransition,knSignedCollarToExterior,hp]
  refine ⟨Hr x hx,rfl,?_⟩
  obtain ⟨c,C0,C,Cd⟩:=actual_true_written_affine_curve_realizes_the_same_tangent x u
  let t:=fun s=>(c s).1
  let ρ:=fun s=>(c s).2.1.val
  let n:=fun s=>(c s).2.2.val
  let C':ℝ→KNExteriorCarrier P:=e∘c
  have eD : MDifferentiableAt STModel STModel e x :=
    ((kn_actual_original_overlap_smooth_in_the_same_published_tangent_atlas P ε lo hi hl hh).1.contMDiffAt
      (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have E₀ : MDifferentiableAt STModel STModel e (c 0) := C0.symm ▸ eD
  have E₁ : MDifferentiableAt RModel STModel C' 0 := E₀.comp 0 C
  have E₂ : (show E from mfderiv RModel STModel C' 0 (1:ℝ))=mfderiv STModel STModel e x u :=
    (mfderiv_comp_apply_of_eq (0:ℝ) eD C C0 (1:ℝ)).trans
      (congrArg (fun v:E=>mfderiv STModel STModel e x v) Cd)
  have obs (i:Fin 5) : HasDerivAt (knGenuineProductObservations U i∘c)
      (mfderiv STModel RModel (knGenuineProductObservations U i) x u) 0 := by
    have F : MDifferentiableAt STModel RModel (knGenuineProductObservations U i) (c 0) :=
      ((kn_actual_open_product_observations_smooth_in_same_atlas U i).contMDiffAt).mdifferentiableAt (by simp)
    apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve c
      (knGenuineProductObservations U i) C F).congr_deriv
    rw [C0]
    exact congrArg (fun v:E=>(show ℝ from mfderiv STModel RModel (knGenuineProductObservations U i) x v)) Cd
  have out (i:Fin 5) : HasDerivAt (knExteriorGenuineObservations P i∘C')
      (mfderiv STModel RModel (knExteriorGenuineObservations P i) y (mfderiv STModel STModel e x u)) 0 := by
    have F : MDifferentiableAt STModel RModel (knExteriorGenuineObservations P i) (C' 0) :=
      ((kn_actual_native_observations_smooth_in_published_atlas P i).contMDiffAt).mdifferentiableAt (by simp)
    apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve C'
      (knExteriorGenuineObservations P i) E₁ F).congr_deriv
    change (show ℝ from mfderiv STModel RModel (knExteriorGenuineObservations P i) (e (c 0))
      (mfderiv RModel STModel C' 0 (1:ℝ)))=_
    rw [C0]
    exact congrArg (fun v:E=>(show ℝ from mfderiv STModel RModel
      (knExteriorGenuineObservations P i) (e x) v)) E₂
  have I : ∀ᶠ s in 𝓝 (0:ℝ),c s∈e.source := by
    have Co := C.continuousAt
    rw [ContinuousAt,C0] at Co
    exact Co.eventually (e.open_source.mem_nhds hx)
  have D := kn_actual_signed_shear_native_velocity_reads_same_actual_five_variations P ε t ρ n 0 w
    (show outer P<ρ 0 by change outer P<(c 0).2.1.val; rwa [C0])
    (obs 0) (obs 1) (fun i=>obs i.succ.succ)
  have vT : HasDerivAt (knExteriorGenuineObservations P 0∘C') B.1.1 0 := by
    have H := D.1
    change HasDerivAt (fun s=>t s-ε*originalKNExteriorClockCorrection P (ρ s)) _ 0 at H
    apply (H.congr_deriv ?_)
    change (knNativeRotateVelocity (-ε*originalKNExteriorAzimuthCorrection P (ρ 0)) w+
      ((-ε/radialDelta P (ρ 0))*w.1.2) • knNativeSameRadialShearDirection P.spin (ρ 0)
        (knActualAxialRotation (-ε*originalKNExteriorAzimuthCorrection P (ρ 0)) (n 0))).1.1=_
    have R : ρ 0=r := congrArg (fun z:KNSignedCollarCarrier lo hi=>z.2.1.val) C0
    have N : n 0=x.2.2.val := congrArg (fun z:KNSignedCollarCarrier lo hi=>z.2.2.val) C0
    rw [R,N]
  have vR : HasDerivAt (knExteriorGenuineObservations P 1∘C') B.1.2 0 := by
    have H := D.2.1
    have Eq : (knExteriorGenuineObservations P 1∘C')=ᶠ[𝓝 0]ρ :=
      I.mono (fun s hs=>Hr (c s) hs)
    have H₂:=H.congr_of_eventuallyEq Eq
    simpa [B,knNativeRotateVelocity,knNativeSameRadialShearDirection,smul_eq_mul] using H₂
  have vN (i:Fin 3) : HasDerivAt (knExteriorGenuineObservations P i.succ.succ∘C') (B.2 i) 0 := by
    have H := D.2.2 i
    have R : ρ 0=r := congrArg (fun z:KNSignedCollarCarrier lo hi=>z.2.1.val) C0
    have N : n 0=x.2.2.val := congrArg (fun z:KNSignedCollarCarrier lo hi=>z.2.2.val) C0
    apply H.congr_deriv
    change (knNativeRotateVelocity (-ε*originalKNExteriorAzimuthCorrection P (ρ 0)) w+
      ((-ε/radialDelta P (ρ 0))*w.1.2) • knNativeSameRadialShearDirection P.spin (ρ 0)
        (knActualAxialRotation (-ε*originalKNExteriorAzimuthCorrection P (ρ 0)) (n 0))).2 i=_
    rw [R,N]
  exact Prod.ext (Prod.ext ((out 0).unique vT) ((out 1).unique vR))
    (funext (fun i=>(out i.succ.succ).unique (vN i)))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_native_overlap_tangent_is_same_rotation_and_principal_shear
