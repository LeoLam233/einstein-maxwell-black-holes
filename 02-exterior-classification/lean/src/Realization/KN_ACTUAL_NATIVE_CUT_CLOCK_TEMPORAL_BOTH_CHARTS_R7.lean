import TOD2_REALIZATION_KN_ACTUAL_CLOCK_DUAL_NEGATIVE_GIVES_SAME_CONE_R4
import TOD2_REALIZATION_ACTUAL_SMOOTH_TWO_SCALAR_CLOCK_DERIVATIVE_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_CLOCK_AND_WHOLE_AFFINE_TRACE_R3
import TOD2_REALIZATION_KN_ACTUAL_BL_PHYSICAL_RADIAL_TIMELIKE_PIECE_R8
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_OBSERVER_CONE

/-! The exact same proposed KN cut clock is strictly increasing
on the genuine physical future cone on both native charts. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "E" => SpaceTimeModel

theorem kn_actual_real_cut_clock_temporal_in_original_BL
    (P:Parameters) (ρ:ℝ) (hρ:0<ρ) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀x:KNExteriorCarrier P,∀u:TVec x,
      FutureCausal (knActualNativeBLMetric P) (knActualNativeBLObserver P) x u→
      0<(show ℝ from mfderiv STModel RModel (knActualOriginalExteriorCutClock P ρ hρ) x u) := by
  let X:=KNExteriorCarrier P
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  change ∀x:X,∀u:TVec x,_
  intro x u H
  let f:=knExteriorGenuineObservations P 0
  let r:=knExteriorGenuineObservations P (Fin.succ (0:Fin 4))
  let W:=knActualOriginalExteriorCutClock P ρ hρ
  let w:=knActualOriginalCutRadial P ρ hρ
  let J:=knActualNativeBLVelocity P x u
  let n:=x.2.2.val
  let c:=knCutoffRadialTimeCoefficient P 1 (actualKNCutRadialBump P ρ hρ (r x)) (r x)
  have pJ := kn_actual_full_native_velocity_reads_true_scalar_differentials P x u
  have C0 := kn_actual_original_cut_radial_all_time_reads P ρ hρ
  have S := kn_actual_native_observations_smooth_in_published_atlas P
  have Eq := original_two_scalar_clock_reads_actual_manifold_directional_rate f r W w x u c
    (fun _=>rfl) ((S 0).contMDiffAt.mdifferentiableAt (by simp))
    ((S (Fin.succ (0:Fin 4))).contMDiffAt.mdifferentiableAt (by simp)) (C0.2.2.1 _ x.2.1.property)
  have σ2 : (1:ℝ)^2=1:=by norm_num
  have O := kn_actual_same_BL_observer_slot_read_without_extra_premise P
  have dt : 0<J.1.1 :=
    (kn_actual_same_native_BL_cone_prices_all_true_slots_and_log_radius P x
      (knActualNativeBLObserver P x) u (O x) H.1 H.2).1
  have N : actualSphereSquare n=1 := by
    simpa only [n,actualSphereSquare,spatialDot,Fin.sum_univ_three,←pow_two] using x.2.2.property
  have s0 : 0≤actualAxisSquare n := by unfold actualAxisSquare;positivity
  have s1 : actualAxisSquare n≤1 := by
    unfold actualAxisSquare
    unfold actualSphereSquare at N
    nlinarith only [N,sq_nonneg (n 2)]
  have B:= (kn_actual_cutoff_radial_plateaux P ρ hρ).2.1 (r x)
  have T := kn_actual_cutoff_temporal_covector_remains_timelike P 1
    (actualKNCutRadialBump P ρ hρ (r x)) (r x) (actualAxisSquare n) σ2 B.1 B.2
    x.2.1.property s0 s1
  have L := kn_actual_same_axial_cone_with_negative_radial_covector_has_positive_rate P _ _ _ c n J.2 N
    x.2.1.property dt ((kn_actual_BL_metric_true_native_square P x u).symm.trans_le H.1) T
  have d0 : (show ℝ from mfderiv STModel RModel f x u)=J.1.1:=pJ.1.symm
  have d1 : (show ℝ from mfderiv STModel RModel r x u)=J.1.2:=pJ.2.1.symm
  exact (Eq.trans (congrArg₂ (fun a b:ℝ=>a+c*b) d0 d1)).symm ▸ L

theorem kn_actual_same_ingress_affine_clock_temporal
    (P:Parameters) (lo hi c:ℝ) (lo0:0≤lo)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let U:=knSignedOpenRadial lo hi
    let K:=KNSignedCollarCarrier lo hi
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀x:K,∀u:TVec x,
      FutureCausal (knActualNativeSignedMetric P U 1)
        (knActualNativeSignedObserver P lo hi 1 (by norm_num)) x u→
      0<(show ℝ from mfderiv STModel RModel
        (fun y:K=>y.1-c-(y.2.1.val-outer P)) x u) := by
  intro U K
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ K:=kn_actual_signed_carrier_manifold lo hi
  let _ : IsManifold STModel ∞ K:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀x:K,∀u:TVec x,_
  intro x u L
  let t:K→ℝ:=knGenuineProductObservations U 0
  let r:K→ℝ:=knGenuineProductObservations U (Fin.succ (0:Fin 4))
  let w:ℝ→ℝ:=fun s=>(-c)-(s-outer P)
  let W:K→ℝ:=fun y=>y.1-c-(y.2.1.val-outer P)
  have dw : HasDerivAt w (-1) (r x) := by
    have Q := (hasDerivAt_const (r x) (-c)).sub ((hasDerivAt_id (r x)).sub_const (outer P))
    exact Q.congr_deriv (by norm_num)
  have S:=kn_actual_open_product_observations_smooth_in_same_atlas U
  have re (y:K) : W y=t y+w (r y) := by
    change y.1-c-(y.2.1.val-outer P)=y.1+(-c-(y.2.1.val-outer P))
    ring
  have p1 := original_two_scalar_clock_reads_actual_manifold_directional_rate t r W w x u (-1) re
    ((S 0).contMDiffAt.mdifferentiableAt (by simp))
    ((S (Fin.succ (0:Fin 4))).contMDiffAt.mdifferentiableAt (by simp)) dw
  let v := knActualNativeOpenVelocity U x u
  have dt : (show ℝ from mfderiv STModel RModel t x u)=v.1.1 := rfl
  have dr : (show ℝ from mfderiv STModel RModel r x u)=v.1.2 := rfl
  have hz : u≠0:=by
    intro H
    let g:E→L[ℝ]E→L[ℝ]ℝ:=knActualNativeSignedMetric P U 1 x
    let N:E:=knActualNativeSignedObserver P lo hi 1 (by norm_num) x
    have C : g u N<0:=L.2
    have U0 : g u N=0 := by
      have Uzero : g (0:E)=0:=g.map_zero
      exact (congrArg (fun a:E=>g a N) (show (u:E)=0 from H)).trans
        (congrArg (fun a:E→L[ℝ]ℝ=>a N) Uzero)
    exact (not_lt_of_ge (le_of_eq U0.symm)) C
  have Q := ((kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone
    P lo hi 1 (by norm_num) lo0 B).2.2 x).2.2 u hz L.1
  have U0 := Q.mp L.2
  change 0<v.1.1-1*v.1.2 at U0
  have pos : 0<v.1.1+(-1)*v.1.2:=by linarith only [U0]
  have Read : (show ℝ from mfderiv STModel RModel W x u)=v.1.1+(-1)*v.1.2:=
    p1.trans (congrArg₂ (fun a b:ℝ=>a+(-1)*b) dt dr)
  exact Read.symm ▸ pos

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_real_cut_clock_temporal_in_original_BL
#print axioms EMClassification.KNConverse.kn_actual_same_ingress_affine_clock_temporal
