import TOD2_REALIZATION_KN_ACTUAL_TWO_PHYSICAL_OBSERVERS_SAME_OVERLAP_FUTURE

/-! On the very same physical BL overlap the two signed
observers have the same time and angular components. Only
the radial signs differ, so one exterior clock selector suffices. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity

theorem kn_actual_axial_observer_rotation_reads_true_same_angular_velocity
    (φ a:ℝ) (n:Spatial) :
    knActualAxialRotation φ (fun j=>a*actualAxisTangent n j)=
      fun j=>a*actualAxisTangent (knActualAxialRotation φ n) j := by
  funext j
  fin_cases j <;> simp [knActualAxialRotation,actualAxisTangent] <;> ring

def knActualNativeSignedObserverInBL (P:Parameters) (ε r:ℝ) (n:Spatial) : W :=
  ((1+radialA P r/radialDelta P r,-ε),
    fun j=>(P.spin/radialA P r+P.spin/radialDelta P r)*actualAxisTangent n j)

theorem kn_actual_signed_observer_reads_all_original_BL_rows_on_overlap
    (P:Parameters) (ε lo hi:ℝ) (eps:ε^2=1) (lo0:0≤lo)
    (hl:lo<outer P) (hh:outer P<hi)
    (B:∀r∈Ioo lo hi,-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalSphericalCollarTransition P ε lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀c∈e.source,
      knActualNativeBLVelocity P (e c) (mfderiv STModel STModel e c
        (knActualNativeSignedObserver P lo hi ε eps c))=
      knActualNativeSignedObserverInBL P ε (e c).2.1.val (e c).2.2.val := by
  intro X K e
  let U:=knSignedOpenRadial lo hi
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K:=knActualSignedProductCharts lo hi
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀c∈e.source,_
  intro c C
  let v:=knActualNativeSignedObserver P lo hi ε eps c
  let w:=knActualNativeOpenVelocity U c v
  let r:=c.2.1.val
  let n:=c.2.2.val
  let φ:=-ε*originalKNExteriorAzimuthCorrection P r
  have hW : w=knNativeRegularSignedObserver (radialA P r) P.spin ε n :=
    ((kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone P lo hi ε eps lo0 B).2.2 c).1
  obtain ⟨hR,hN,Y⟩:=kn_actual_original_native_overlap_tangent_is_same_rotation_and_principal_shear
    P ε lo hi hl hh c C v
  change knActualNativeBLVelocity P (e c) (mfderiv STModel STModel e c v)=_
  rw [Y,hR,hN]
  have d : radialDelta P r≠0:=
    (kn_original_bl_exterior_positivity_and_radial_cap P r 0 C (by norm_num) (by norm_num)).2.1.ne'
  change knNativeRotateVelocity φ w+((-ε/radialDelta P r)*w.1.2) •
    knNativeSameRadialShearDirection P.spin r (knActualAxialRotation φ n)=_
  rw [hW]
  have J : (-ε/radialDelta P r)*(-ε)=(radialDelta P r)⁻¹ := by
    field_simp [d]
    nlinarith only [eps]
  change knNativeRotateVelocity φ (knNativeRegularSignedObserver (radialA P r) P.spin ε n)+
    ((-ε/radialDelta P r)*(-ε)) • knNativeSameRadialShearDirection P.spin r (knActualAxialRotation φ n)=_
  rw [J]
  apply Prod.ext
  · apply Prod.ext <;> simp [knNativeRotateVelocity,knNativeRegularSignedObserver,knNativeSameRadialShearDirection,
      knActualNativeSignedObserverInBL,radialA,div_eq_mul_inv,r,mul_comm]
  · change knActualAxialRotation φ (fun j=>P.spin/radialA P r*actualAxisTangent n j)+
      (radialDelta P r)⁻¹ • (fun j=>P.spin*actualAxisTangent (knActualAxialRotation φ n) j)=_
    rw [kn_actual_axial_observer_rotation_reads_true_same_angular_velocity]
    funext j
    simp [knActualNativeSignedObserverInBL,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,r,φ,n]
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_axial_observer_rotation_reads_true_same_angular_velocity
#print axioms EMClassification.KNConverse.kn_actual_signed_observer_reads_all_original_BL_rows_on_overlap
