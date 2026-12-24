import TOD2_FORWARD_KN_ACTUAL_AN_ORIGINAL_ERNST_CHART_AND_ITS_SINGLE_SPACELIKE_HORIZONTAL_ZERO_SLICE_GIVE_ALL_TRUE_PATTERNS_OF_METRIC_SHIFT_AXIS_AND__HADF8D60328_M105
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_NATIVE_STATIONARY_ROOM_RETAINS_THE_ORIGINAL_FOUR_DIMENSIONAL_ELECTROVAC_TENSORS_WHILE_ITS_OWN_NORMAL_QUOTIE_HB8D367A95A_M102
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_single_original_Ernst_graph_produces_one_genuine_fourd_electrovac_representative_and_its_own_three_dimensional_normal_chart_simultaneously_normalizing_its_true_metric_shift_and_curvature
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (x:E) (hx:x∈Ω):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let SR:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let π:=restActualGraphProjection
    let ι:=restTimeWrittenSlice 0
    let h:=fun y=>restMassPhysicalSpatialBlock G (ι y)
    let X:=fun y=> (actualRecoveryTrueProductShift G (ι y)).ofLp
    let Q:=fun y=>SR (ι y)
    (∀y,ι y∈Ω → ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) →
      ∃(V:CanonicalRotationPrimitive Ω U K) (f ginv:SpaceModel→SpaceModel),
        let A:=registeredAngleMetric g U V.angle t
        let base:=knActualShiftedHorizontalBasis (fun z=>w z-V.angle t z)
        let σ:=ginv∘π
        let J:=actualSpatialJacobian f
        let W:=knActualHorizontalBasisChange (fun i:Ix3=>base i.succ) (fun a i z=>J (σ z) a i)
        let k:=actualCoordinatePull f h
        let X':=fun y=> (J y)⁻¹ *ᵥ X (f y)
        let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
        V.angle t x=w x ∧ ContDiff ℝ ∞ f ∧ f 0=π x ∧ ginv (π x)=0 ∧
          J 0=actualSpinFrame (h (π x)) ∧ k 0=1 ∧
          (∀d a b,normCutSpatialPartial (fun y=>k y a b) 0 d=0) ∧
          ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ σ z ∧ (∀a i,DifferentiableAt ℝ (fun u=>J (σ u) a i) z) ∧
            (∀i,fderiv ℝ σ z (W i z)=endUnitAxis i) ∧
            (∀i j,chartB A z (W i z) (W j z)=k (σ z) i j) ∧
            (∀i,chartB A z (eAxis 0) (W i z)=(k (σ z) *ᵥ X' (σ z)) i) ∧
            ∀i j,chartTrueFieldBracket (W i) (W j) z=
              (actualHorizontalChartDensity k (σ z) • horizontalCurvatureMatrix (c' (σ z))) i j • eAxis 0:=by
  intro U t D w G SR π ι h X Q hp
  obtain ⟨V,matchAt,old⟩:=kn_actual_one_original_Ernst_source_with_its_single_spacelike_horizontal_zero_slice_supplies_its_genuine_moving_electrovac_frame_native_metric_shift_curvature_stationary_bracket_and_unit_quotient_axes_everywhere_without_entrywise_assumptions Ω g Er Φ F K P safe x hx hp
  let A:=registeredAngleMetric g U V.angle t
  let b:=fun z=>w z-V.angle t z
  let base:=knActualShiftedHorizontalBasis b
  let a:=π x
  have ha:ι a∈Ω:=(kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe x hx).1
  have reg:=actual_recovery_the_true_prescribed_native_gauge_has_its_entire_Levi_Civita_connection_from_the_original_physical_chart Ω g Er Φ F K P safe
  have sym:∀ᶠ y in 𝓝 a,(h y).transpose=h y:=by
    apply Filter.Eventually.of_forall
    intro y
    have sy:=(actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t (ι y))
    ext i j
    exact congrFun (congrFun sy i.succ) j.succ
  have dd(i j:Ix3):DifferentiableAt ℝ (fun y=>h y i j) a:=
    ((((reg.1 i.succ j.succ).contDiffAt (P.ernst.isOpen.mem_nhds ha)).differentiableAt (by simp)).comp a (rest_time_written_slice_hasFDerivAt 0 a).differentiableAt)
  have rows:∀ᶠ z in 𝓝 x,(∀i:Ix3,DifferentiableAt ℝ (base i.succ) z) ∧ (∀i:Ix3,π (base i.succ z)=endUnitAxis i) ∧
      (∀i j:Ix3,chartB A z (base i.succ z) (base j.succ z)=h (π z) i j) ∧
      (∀i:Ix3,chartB A z (eAxis 0) (base i.succ z)=(h (π z) *ᵥ X (π z)) i) ∧
      (∀i j:Ix3,chartTrueFieldBracket (base i.succ) (base j.succ) z=Q (π z) i j • eAxis 0) ∧ (Q (π z)).transpose= -Q (π z):=by
    filter_upwards [P.ernst.isOpen.mem_nhds hx] with z hz
    obtain ⟨sm,ax,gr,sh,_,br,sk⟩:=old z hz
    exact ⟨fun i=>(sm i.succ).differentiableAt (by simp),ax,gr,sh,br,sk⟩
  obtain ⟨f,ginv,fs,fx,gx,j0,k0,dk,active⟩:=kn_actual_an_original_moving_stationary_horizontal_room_produces_its_same_positive_normal_spatial_chart_and_one_true_spacetime_germ_with_all_reparametrized_horizontal_Gram_shift_vertical_curvature_and_projection_rows π A (fun i:Ix3=>base i.succ) (eAxis 0) h Q X x sym (hp a ha) dd rows
  exact ⟨V,f,ginv,matchAt,fs,fx,gx,j0,k0,dk,active⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_original_Ernst_graph_produces_one_genuine_fourd_electrovac_representative_and_its_own_three_dimensional_normal_chart_simultaneously_normalizing_its_true_metric_shift_and_curvature
