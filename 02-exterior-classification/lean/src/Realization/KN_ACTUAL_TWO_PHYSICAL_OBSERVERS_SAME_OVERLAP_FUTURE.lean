import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_OBSERVER_CONE
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TRANSITION_DIFFERENTIAL_R7
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OBSERVER_JOINT_SMOOTH_R8
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TO_BL_TWO_FIELDS_R5

/-! The original future cones on both ordinary signed root
patches agree with the physical BL future cone. The true
principal shear sends the collar observer to positive BL time,
not merely to some timelike direction of unknown sign. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_signed_observer_points_into_same_BL_future_on_whole_overlap
    (P:Parameters) (lo hi ε:ℝ) (eps:ε^2=1) (lo0:0≤lo)
    (hl:lo<outer P) (hh:outer P<hi)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
    let U:=knSignedOpenRadial lo hi
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀c∈e.source,
      let v:=mfderiv STModel STModel e c (knActualNativeSignedObserver P lo hi ε eps c)
      FutureTimelike (knActualNativeBLMetric P) (knActualNativeBLObserver P) (e c) v := by
  intro e U
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi):=knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (KNSignedCollarCarrier lo hi):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀ c∈e.source,_
  intro c C v
  let r:=c.2.1.val
  let n:=c.2.2.val
  let sc:=knActualNativeSignedObserver P lo hi ε eps c
  let y:=e c
  let J:=knActualNativeBLVelocity P y
  have ⟨Obs,ST,_⟩:=(kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone P lo hi ε eps lo0 B).2.2 c
  have ⟨rY,nY,hV⟩:=kn_actual_original_native_overlap_tangent_is_same_rotation_and_principal_shear
    P ε lo hi hl hh c C sc
  have dr : 0<radialDelta P r :=
    (kn_original_bl_exterior_positivity_and_radial_cap P r 0 C (by norm_num) (by norm_num)).2.1
  have Ar : 0<radialA P r := by
    have r0:0<r:=lo0.trans_lt c.2.1.property.1
    unfold radialA
    positivity
  have J₀ : 0<(J v).1.1 := by
    have h:=congrArg (fun a:KNModelVelocity=>a.1.1) hV
    rw [Obs] at h
    have q : (J v).1.1=1+radialA P r/radialDelta P r:=by
      change (J v).1.1=1+((-ε/radialDelta P r)*(-ε))*radialA P r at h
      rw [h]
      field_simp [dr.ne']
      nlinarith only [eps,congrArg (fun x:ℝ=>x*radialA P r) eps]
    rw [q]
    positivity
  have T₀ : knActualNativeBLMetric P y v v<0 := by
    have Q := (kn_actual_native_signed_and_BL_two_fields_pull_exactly_on_original_overlap
      P ε lo hi 0 0 hl hh eps c C sc sc).1
    exact Q.trans_lt ST
  have O : ContMDiff RModel STModel ∞ (knActualBLObserverCurve P y) :=
    (kn_actual_native_observer_curve_jointly_smooth P).comp (contMDiff_id.prodMk contMDiff_const)
  have Y := kn_actual_manifold_BL_observer_has_its_own_true_slots P y
    (O.contMDiffAt.mdifferentiableAt (by simp)) (fun i=>
      (kn_actual_native_observations_smooth_in_published_atlas P i).contMDiffAt.mdifferentiableAt (by simp))
  have N : actualSphereSquare y.2.2.val=1 := by
    have S:=y.2.2.property
    unfold spatialDot at S
    rw [Fin.sum_univ_three] at S
    simpa only [actualSphereSquare,pow_two] using S
  have Q : knActualNativeBLMetric P y v (knActualNativeBLObserver P y)<0 := by
    change knActualWholeSphereExteriorBilinear (radialA P y.2.1.val) P.spin (radialDelta P y.2.1.val)
      y.2.2.val (J v) (J (knActualNativeBLObserver P y))<0
    rw [Y]
    have ⟨p,eq⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P y.2.1.val y.2.2.val
      (J v) N y.2.1.property
    rw [eq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr p) J₀
  exact ⟨T₀,Q⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_signed_observer_points_into_same_BL_future_on_whole_overlap
