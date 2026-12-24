import TOD2_REALIZATION_KN_ACTUAL_Q_BL_FAR_ELECTROVAC_DATA
import TOD2_REALIZATION_ACTUAL_PHYSICAL_EQUIVALENT_REGULAR_SOURCE_CHART
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_SMOOTH

/-! The entire original native BL nonpolar region satisfies its
own electrovac equations in every real receiving chart. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace ConverseGlue EMClassification.Tod3.ChartCovariance
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_full_BL_nonpolar_original_electrovac
    (P:Parameters) (Qe Qm:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀ (p:KNExteriorCarrier P) (y:E),y∈(extChartAt STModel p).target→
      |((extChartAt STModel p).symm y).2.2.val 2|<1→
      EinsteinMaxwellAt (coordTensor (knActualNativeBLMetric P) p)
        (coordTensor (knActualNativeBLFaraday P Qe Qm) p) y := by
  let U:=knExteriorOpenRadial P
  let X:=KNExteriorCarrier P
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNTrueOpenProduct U):=
    kn_actual_original_carrier_smooth U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNTrueOpenProduct U):=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀(p:X) (y:E),_
  intro p y Y N
  let D:=knActualNativeQRoom U
  let f:=knActualNativeQProductMap U
  let g:=knActualNativeBLMetric P
  let F:=knActualNativeBLFaraday P Qe Qm
  let g₀:=actualKNWrittenMetric P
  let F₀:=knActualExplicitQFaraday P.spin Qe Qm
  let O:=actualKNPositiveOrientationBox (outer P)
  have D₀ : (D:Set E)⊆O:=fun _ x=>x
  have rp (x:E) (X:x∈(D:Set E)) : 0<axisRead 1 x:=
    (kn_offshell_actual_written_exterior_positivity P x (D₀ X)).1
  obtain ⟨x,h⟩:=kn_actual_native_Q_reaches_every_original_nonpolar_stationary_point U
    ((extChartAt STModel p).symm y) N
  have gS (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>g₀ z i j) (D:Set E) :=
    (kn_offshell_actual_written_metric_smooth P i j).mono D₀
  have FS (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>F₀ z i j) (D:Set E) :=
    fun z Z=>(kn_actual_explicit_Q_native_rational_pencil_analytic P.spin Qe Qm z (rp z Z) i j).contDiffAt.contDiffWithinAt
  have symF (z:E) (_:z∈(D:Set E)) : (F₀ z).transpose= -F₀ z := by
    ext i j
    change F₀ z j i= -F₀ z i j
    unfold F₀ knActualExplicitQFaraday knActualQWedge
    ring
  have pullEq (z:D) (i j:Ix4) :
      g (f z) (mfderiv STModel STModel f z (eAxis i)) (mfderiv STModel STModel f z (eAxis j))=g₀ z.val i j ∧
      F (f z) (mfderiv STModel STModel f z (eAxis i)) (mfderiv STModel STModel f z (eAxis j))=F₀ z.val i j := by
    let J:=knActualNativeOpenVelocity U (f z)
    let di:E:=mfderiv STModel STModel f z (eAxis i)
    let dj:E:=mfderiv STModel STModel f z (eAxis j)
    let r:=axisRead 1 z.val
    let q:=axisRead 2 z.val
    let φ:=axisRead 3 z.val
    let n:=knActualPositiveLatSphere q φ
    have H:=kn_actual_native_Q_product_differential_has_its_own_true_five_slots U z
    change knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n (J di) (J dj)=_∧
      knNativeDyonicPencil P.spin r Qe Qm n (J di) (J dj)=_
    have Di : J di=((axisRead 0 (eAxis i),axisRead 1 (eAxis i)),
      knActualPositiveLatVelocity q φ (axisRead 2 (eAxis i)) (axisRead 3 (eAxis i))) := H (eAxis i)
    have Dj : J dj=((axisRead 0 (eAxis j),axisRead 1 (eAxis j)),
      knActualPositiveLatVelocity q φ (axisRead 2 (eAxis j)) (axisRead 3 (eAxis j))) := H (eAxis j)
    rw [Di,Dj]
    exact ⟨kn_native_Q_original_BL_metric_matches_true_exterior_written_rows P z.val (rp z.val z.property) z.property.2 i j,
      kn_native_Q_explicit_both_charge_fields_match_BL_physical_tangent_axes
        P Qe Qm z.val z.property.2 (rp z.val z.property) i j⟩
  exact actual_physical_equations_in_any_chart_from_same_regular_parametrized_source D f
    (kn_actual_Q_into_true_native_atlas_is_smooth U) (kn_actual_native_Q_product_differential_is_bijective U)
    g F g₀ F₀ pullEq gS FS (kn_offshell_actual_written_metric_symm P) symF
    (fun z Z=>(kn_offshell_actual_written_metric_lorentz P z (D₀ Z)).1)
    (fun z Z=>kn_actual_same_written_BL_q_explicit_dyonic_electrovac_all_exterior_radii P Qe Qm C z (D₀ Z))
    p y Y x h

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_full_BL_nonpolar_original_electrovac
