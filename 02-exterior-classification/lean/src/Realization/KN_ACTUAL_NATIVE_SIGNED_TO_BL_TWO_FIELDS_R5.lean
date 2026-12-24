import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TRANSITION_DIFFERENTIAL_R7
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_METRIC_EXACT_COLLAR_SHEAR_R3
import TOD2_REALIZATION_KN_ACTUAL_AXIAL_ROTATION_PRESERVES_NATIVE_FIELDS_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SPHERE_TRUE_TANGENT_R7
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_R2

/-! Both native KN tensors agree on the true signed/BL gluing map,
including the axes. The physical tangent is its actual manifold
differential, not a stipulated velocity conversion. -/
namespace EMClassification.KNConverse
open Set Filter Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation "E" => SpaceTimeModel
local notation "K" => KNModelVelocity

theorem kn_actual_native_signed_and_BL_two_fields_pull_exactly_on_original_overlap
    (P:Parameters) (ε lo hi Qe Qm:ℝ) (hl:lo<outer P) (hh:outer P<hi) (eps:ε^2=1) :
    let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
    let U:=knSignedOpenRadial lo hi
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ x∈e.source,∀u v:TVec x,
      let D:=mfderiv STModel STModel e x
      knActualNativeBLMetric P (e x) (D u) (D v)=knActualNativeSignedMetric P U ε x u v ∧
      knActualNativeBLFaraday P Qe Qm (e x) (D u) (D v)=knActualNativeOpenFaraday P U Qe Qm x u v := by
  let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
  let U:=knSignedOpenRadial lo hi
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀x∈e.source,∀u v:TVec x,_
  intro x hx u v D
  let y:=e x
  let r:=x.2.1.val
  let φ:= -ε*originalKNExteriorAzimuthCorrection P r
  let n:=x.2.2.val
  let n':=knActualAxialRotation φ n
  let J:=knActualNativeOpenVelocity U x
  let d:= -ε/radialDelta P r
  let A:=knNativeSameRadialShearDirection P.spin r n'
  let R:=knNativeRotateVelocity φ
  let Z:=fun w:K=>w+(d*w.1.2) • A
  have L w := kn_actual_original_native_overlap_tangent_is_same_rotation_and_principal_shear P ε lo hi hl hh x hx w
  have rr : y.2.1.val=r := (L u).1
  have nn : y.2.2.val=n' := (L u).2.1
  have vv (w:TVec x) : knActualNativeBLVelocity P y (D w)=Z (R (J w)) := (L w).2.2
  have hr : outer P<r := rr ▸ y.2.1.property
  have ⟨r0,δ,_,_,_⟩:=kn_original_bl_exterior_positivity_and_radial_cap P r 0 hr le_rfl (by norm_num)
  have N : actualSphereSquare n'=1 := by
    rw [←nn]
    simpa only [actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using y.2.2.property
  have Sn : knNativeSigma P.spin r (n' 2)≠0 := by
    unfold knNativeSigma
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have S : wholeSphereSigma (r^2+P.spin^2) P.spin n'≠0 := by
    convert Sn using 1
    simp [knNativeSigma,wholeSphereSigma]
    ring
  have AV : knNativeSphereTangency n' A := by
    simp [knNativeSphereTangency,A,knNativeSameRadialShearDirection,actualAxisTangent]
    ring
  have tang (w:TVec x) : knNativeSphereTangency n' (R (J w)) := by
    have T := kn_actual_five_native_velocity_rows_hit_the_true_sphere_tangent P y (D w)
    rw [nn,vv] at T
    change n' 0*A.2 0+n' 1*A.2 1+n' 2*A.2 2=0 at AV
    change n' 0*(Z (R (J w))).2 0+n' 1*(Z (R (J w))).2 1+n' 2*(Z (R (J w))).2 2=0 at T
    unfold knNativeSphereTangency
    have S (i:Fin 3) : ((d*(R (J w)).1.2) • A).2 i=d*(R (J w)).1.2*A.2 i := rfl
    simp only [Z,Prod.snd_add,Pi.add_apply,S] at T
    linear_combination T-(d*(R (J w)).1.2)*AV
  have rot := kn_native_genuine_fixed_axial_rotation_preserves_all_true_model_fields
    (radialA P r) P.spin (radialDelta P r) ε r Qe Qm φ n (J u) (J v)
  have metric := kn_actual_whole_sphere_metric_exact_BL_signed_overlap_after_true_radial_shear
    P.spin r (radialDelta P r) ε n' (R (J u)) (R (J v)) N S δ.ne' eps
  have field := kn_native_both_dyonic_fields_invariant_under_actual_collar_velocity_change
    P.spin r Qe Qm d n' (R (J u)) (R (J v)) N (tang u) (tang v) Sn
  constructor
  · change knActualWholeSphereExteriorBilinear (radialA P y.2.1.val) P.spin (radialDelta P y.2.1.val)
        y.2.2.val (knActualNativeBLVelocity P y (D u)) (knActualNativeBLVelocity P y (D v))=
      knActualWholeSphereSignedBilinear (radialA P r) P.spin (radialDelta P r) ε n (J u) (J v)
    rw [rr,nn,vv,vv]
    exact metric.trans rot.2.1
  · change knNativeDyonicPencil P.spin y.2.1.val Qe Qm y.2.2.val
      (knActualNativeBLVelocity P y (D u)) (knActualNativeBLVelocity P y (D v))=
      knNativeDyonicPencil P.spin r Qe Qm n (J u) (J v)
    rw [rr,nn,vv,vv]
    exact field.trans rot.2.2

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_signed_and_BL_two_fields_pull_exactly_on_original_overlap
