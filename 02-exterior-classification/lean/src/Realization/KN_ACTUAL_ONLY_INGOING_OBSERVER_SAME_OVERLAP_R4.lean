import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_SIGNED_SMOOTH_OBSERVER_R2
import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_BL_SMOOTH_OBSERVER
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_TRANSITION_DIFFERENTIAL_R7
import TOD2_REALIZATION_KN_ACTUAL_SIGNED_OBSERVER_ALL_NATIVE_BL_COLUMNS_R3
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_BL_VELOCITY_INJECTIVE_R7

/-! The real differential of the original ingoing overlap
matches the two smooth physical observers on all shared points. -/
namespace EMClassification.KNConverse
open Set Filter Function TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity

theorem kn_actual_original_only_ingoing_observer_same_overlap_differential
    (P:Parameters) (lo hi ρ:ℝ)
    (hl:lo<outer P) (hh:outer P<hi) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let U:=knSignedOpenRadial lo hi
    let e:=knOriginalSphericalCollarTransition P 1 lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀(x:K) (_hx:x∈e.source) (v:TVec x) (w:TVec (e x)),
      knActualNativeOpenVelocity U x v=
        ((1,knActualOnlyIngoingSignedRadial P lo hi ρ x),
           fun j=>knActualOnlyIngoingSignedAxial P lo hi ρ x*actualAxisTangent x.2.2.val j)→
      knActualNativeBLVelocity P (e x) w=
        ((knActualOnlyIngoingBLObserverTime P ρ (e x),knActualOnlyIngoingBLObserverRadial P ρ (e x)),
           fun j=>knActualOnlyIngoingBLObserverAxial P ρ (e x)*actualAxisTangent (e x).2.2.val j)→
      mfderiv STModel STModel e x v=w := by
  intro X K U e
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀(x:K) (hx:x∈e.source) (v:TVec x) (w:TVec (e x)),_
  intro x hx v w V W₀
  let J:=knActualNativeBLVelocity P (e x)
  have J0 : Injective J:=kn_actual_original_native_BL_velocity_injective_on_its_true_tangent P (e x)
  apply J0
  let r:=x.2.1.val
  let n:=x.2.2.val
  let φ:= -(1:ℝ)*originalKNExteriorAzimuthCorrection P r
  let χ:=knActualOnlyIngoingBump P ρ r
  let N:=knActualAxialRotation φ n
  let A:=radialA P r
  let Δ:=radialDelta P r
  let Ω:=horizonShift P r (actualAxisSquare n)
  let rot:=P.spin/A
  obtain ⟨R0,N0,H⟩:=kn_actual_original_native_overlap_tangent_is_same_rotation_and_principal_shear
    P 1 lo hi hl hh x hx v
  have S : actualAxisSquare N=actualAxisSquare n := by
    calc
      _=(n 0^2+n 1^2)*(Real.sin φ^2+Real.cos φ^2) := by
        simp [-Real.sin_sq_add_cos_sq,N,actualAxisSquare,knActualAxialRotation]
        ring
      _=_ := by rw [Real.sin_sq_add_cos_sq,mul_one];rfl
  have eq : knActualNativeOpenVelocity U x v=
      ((1,-χ),fun j=>((1-χ)*Ω+χ*rot)*actualAxisTangent n j) := V
  have eq' : J w=((1+χ*(A/Δ),-χ),fun j=>((1-χ)*Ω+χ*(rot+P.spin/Δ))*actualAxisTangent N j) := by
    change knActualNativeBLVelocity P (e x) w=_
    rw [W₀]
    unfold knActualOnlyIngoingBLObserverTime knActualOnlyIngoingBLObserverRadial knActualOnlyIngoingBLObserverAxial
    dsimp only
    rw [R0,N0,S]
  change knActualNativeBLVelocity P (e x) (mfderiv STModel STModel e x v)=J w
  rw [H,eq,eq']
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change 1+((-(1:ℝ)/Δ)*(-χ))*A=1+χ*(A/Δ)
    ring
  · change -χ+((-(1:ℝ)/Δ)*(-χ))*0= -χ
    ring
  · change knActualAxialRotation φ
      (fun j=>((1-χ)*Ω+χ*rot)*actualAxisTangent n j)+
      ((-(1:ℝ)/Δ)*(-χ)) • (fun j=>P.spin*actualAxisTangent N j)=_
    rw [kn_actual_axial_observer_rotation_reads_true_same_angular_velocity]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_only_ingoing_observer_same_overlap_differential
