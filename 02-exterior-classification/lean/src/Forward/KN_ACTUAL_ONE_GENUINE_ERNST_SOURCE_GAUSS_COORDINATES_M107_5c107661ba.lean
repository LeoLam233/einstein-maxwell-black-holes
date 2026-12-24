import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ERNST_GRAPH_CONSTRUCTS_ITS_TRUE_ELECTROVAC_REPRESENTATIVE_AND_ITS_OWN_ORIENTED_NORMAL_SPATIAL_COORDINATES_W_HA03113AF54_M105
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_MOVING_NORMAL_CHART_PRESERVES_SMOOTHNESS_AND_ORIGINAL_TIME_COMMUTATION_ON_ONE_FIXED_OPEN_INVERSE_SPATIAL_ROOM_AND_RETURNS_ITS_TRUE_GAUSS_FLUX_EVERYWHERE_M104
import TOD2_FORWARD_KN_ACTUAL_ONE_RAW_ERNST_CHART_WITH_SPACELIKE_PHYSICAL_HORIZONTAL_GRAM_AT_ONE_EVENT_GENERATES_A_SINGLE_OPEN_FOUR_DIMENSIONAL_UNIT__H7840DAF2B8_M105
import TOD2_FORWARD_KN_ACTUAL_ONE_NATIVE_SPACELIKE_EVENT_IN_A_SMOOTH_STATIONARY_GAUGE_GIVES_ONE_OPEN_WINDOW_WHERE_THE_FULL_PHYSICAL_MOVING_NORMAL_IS__H3E705347DB_M105
import TOD2_FORWARD_KN_ACTUAL_EVERY_SPECIFIED_REGULAR_ELECTROVAC_PRIMITIVE_HAS_THE_SAME_ORIGINAL_PHYSICAL_STATIONARY_HORIZONTAL_FRAME_GRAM_CURL_AND_TRUE_TIME_ROW_THROUGHOUT_THE_FULL_ERNST_ROOM_M105
import TOD2_FORWARD_KN_ACTUAL_THE_NONLINEAR_NORMAL_GAUSS_FRAME_OF_THE_POINT_MATCHED_ORIGINAL_ELECTROVAC_PRIMITIVE_IS_LITERAL_EQUAL_TO_THE_SOURCE_DIRA_H8BEBB485B6_M104
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_raw_original_Ernst_chart_and_its_native_spacelike_zero_section_generate_one_electrovac_gauge_both_true_normal_coordinates_the_same_future_full_tetrad_and_every_metric_shift_and_bracket_on_a_common_open_neighborhood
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
      ∃(V:CanonicalRotationPrimitive Ω U K) (f:SpaceModel→SpaceModel) (inv:OpenPartialHomeomorph SpaceModel SpaceModel),
        let ginv:=fun y:SpaceModel=>inv.symm y
        let A:=registeredAngleMetric g U V.angle t
        let b:=fun z=>w z-V.angle t z
        let base:=knActualShiftedHorizontalBasis b
        let n:=fun z=>knActualMovingHorizontalVector base z (restMassTrueGraphNormal G z)
        let σ:=ginv∘π
        let J:=actualSpatialJacobian f
        let W:=knActualHorizontalBasisChange (fun i:Ix3=>base i.succ) (fun a i z=>J (σ z) a i)
        let k:=actualCoordinatePull f h
        let X':=fun y=> (J y)⁻¹ *ᵥ X (f y)
        let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
        V.angle t x=w x ∧ ContDiff ℝ ∞ f ∧ f 0=π x ∧ σ x=0 ∧ J 0=actualSpinFrame (h (π x)) ∧ 0<(J 0).det ∧
          k 0=1 ∧ (∀d a b,normCutSpatialPartial (fun y=>k y a b) 0 d=0) ∧ 
          (normFrameRows (actualHorizontalGaussFullFrame W n x)).transpose=knActualNativeHorizontalSpinTetrad G x ∧
          0<(knActualNativeHorizontalSpinTetrad G x).det ∧
          ∀ᶠ z in 𝓝 x, z∈Ω ∧ ContDiffAt ℝ ∞ σ z ∧ (∀i,ContDiffAt ℝ ∞ (W i) z) ∧ ContDiffAt ℝ ∞ n z ∧
            chartB A z (n z) (n z)= -1 ∧ chartB A z (n z) (eAxis 0)= -restMassTrueGraphLapse G z ∧
            (∀i,chartB A z (n z) (W i z)=0) ∧ (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (W i) z=0) ∧
            (∀i,fderiv ℝ σ z (W i z)=endUnitAxis i) ∧
            (∀i j,chartB A z (W i z) (W j z)=k (σ z) i j) ∧
            (∀i,chartB A z (eAxis 0) (W i z)=(k (σ z) *ᵥ X' (σ z)) i) ∧
            ∀i j,chartTrueFieldBracket (W i) (W j) z=(actualHorizontalChartDensity k (σ z) • horizontalCurvatureMatrix (c' (σ z))) i j • eAxis 0:=by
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
  have rows:∀ᶠ z in 𝓝 x,(∀i:Ix3,ContDiffAt ℝ ∞ (base i.succ) z) ∧
      (∀i:Ix3,chartTrueFieldBracket (fun _=>eAxis 0) (base i.succ) z=0) ∧
      (∀i:Ix3,π (base i.succ z)=endUnitAxis i) ∧
      (∀i j:Ix3,chartB A z (base i.succ z) (base j.succ z)=h (π z) i j) ∧
      (∀i:Ix3,chartB A z (eAxis 0) (base i.succ z)=(h (π z) *ᵥ X (π z)) i) ∧
      (∀i j:Ix3,chartTrueFieldBracket (base i.succ) (base j.succ) z=Q (π z) i j • eAxis 0) ∧ (Q (π z)).transpose= -Q (π z):=by
    filter_upwards [P.ernst.isOpen.mem_nhds hx] with z hz
    obtain ⟨sm,ax,gr,sh,st,br,sk⟩:=old z hz
    exact ⟨fun i=>sm i.succ,st,ax,gr,sh,br,sk⟩
  obtain ⟨f,inv,L,_,ac,_,_,_,_,jpos,fs,fx,g0,j0,k0,dk,active⟩:=
    kn_actual_one_open_true_spatial_normal_inverse_of_the_original_stationary_quotient_simultaneously_pays_all_smooth_moving_axes_real_Gauss_brackets_and_time_commutation π A (fun i:Ix3=>base i.succ) (eAxis 0) h Q X x rest_actual_graph_projection_axis0 sym (hp a ha) dd rows
  let σ: E→SpaceModel:=(fun y:SpaceModel=>inv.symm y)∘π
  let J:=actualSpatialJacobian f
  let W:=knActualHorizontalBasisChange (fun i:Ix3=>base i.succ) (fun a i z=>J (σ z) a i)
  let n:=fun z=>knActualMovingHorizontalVector base z (restMassTrueGraphNormal G z)
  have sy:(G x).transpose=G x:=actual_registered_metric_symmetry g U (fun _=>w) P.gSymm t x
  obtain ⟨_,_,hRead,_,_⟩:=kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe x hx
  have sp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) v:=by rw [←hRead];exact hp a ha
  have pos:0<(restMassPhysicalSpatialBlock G x).det:=(rest_mass_actual_spacelike_written_block_has_adapted_frame G x (reg.2.2 x hx) (reg.2.1 x hx) sy sp).1
  have all:=kn_actual_every_specified_original_electrovac_primitive_not_just_a_separately_chosen_one_has_the_full_stationary_physical_horizontal_frame_metric_and_curl_on_the_same_Ernst_room Ω g Er Φ F K P safe V
  let R:=fun z:E=>fun i j:Ix4=>realExteriorChart w z i j-(registeredPrimitiveTheta U K 0 z i j).re
  have use(z:E) (hz:z∈Ω):base 0 z=eAxis 0 ∧ (∀i,ContDiffAt ℝ ∞ (base i) z) ∧
      (∀i j,chartB A z (base i z) (base j z)=G z i j) ∧
      (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (base i) z=0) ∧
      (∀i j,chartTrueFieldBracket (base i) (base j) z=R z i j • eAxis 0):=by
    obtain ⟨ze,es,gr,com,br,_,_⟩:=all z hz
    exact ⟨ze,es,gr,com,br⟩
  obtain ⟨B,oB,xB,ss,_,nd,slots⟩:=kn_actual_a_single_spacelike_spatial_block_of_the_given_electrovac_moving_frame_produces_an_open_smooth_normal_and_positive_lapse_window_for_that_same_specified_primitive Ω P.ernst.isOpen G A base R x hx reg.1 reg.2.2 reg.2.1 pos use
  have b0:b x=0:=sub_eq_zero.mpr matchAt.symm
  have cen:=kn_actual_at_the_true_point_matching_event_the_full_normal_Gauss_frame_after_the_nonlinear_spatial_rechart_is_the_very_same_four_tetrad_of_the_original_Dirac_bulk_orientation_and_Maxwell_slots G x b h a σ f b0 g0 hRead j0 (reg.2.2 x hx) (reg.2.1 x hx) sy sp
  have det0:0<(J 0).det:=by simpa only [g0] using (jpos (π x) ac)
  refine ⟨V,f,inv,matchAt,fs,fx,g0,j0,det0,k0,dk,cen.2.1,?_,?_⟩
  · simpa only [cen.2.1] using cen.2.2.1
  · filter_upwards [active,oB.mem_nhds xB] with z hz zb
    obtain ⟨sd,_,ws,stat,axis,gram,shift,br⟩:=hz
    obtain ⟨_,_,_,_,_,un,nt,per⟩:=slots z zb
    refine ⟨ss zb,sd,ws,nd.contDiffAt (oB.mem_nhds zb),un,nt,?_,stat,axis,gram,shift,br⟩
    intro i
    change chartB A z (n z) (∑a:Ix3,J (σ z) a i • base a.succ z)=0
    have pe(a:Ix3):chartB A z (n z) (base a.succ z)=0:=per a
    simp [map_sum,map_smul,pe]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_raw_original_Ernst_chart_and_its_native_spacelike_zero_section_generate_one_electrovac_gauge_both_true_normal_coordinates_the_same_future_full_tetrad_and_every_metric_shift_and_bracket_on_a_common_open_neighborhood
