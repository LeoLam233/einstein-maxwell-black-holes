import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_ERNST_SOURCE_AND_ITS_SPACELIKE_ORIGINAL_SECTION_AUTOMATICALLY_GENERATE_BOTH_THE_UNIT_NORMAL_AND_THE_CURL_IN_THE_SAME_ORIENTED_GAUSS_COORDINATES_M107
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_NONSTATIC_ELECTROVAC_GAUSS_SCALAR_IN_ITS_OWN_NONLINEAR_NORMAL_CHART_IS_PAID_BY_ITS_TRUE_GRAM_SHIFT_CURVATU_H4C3380403B_M105
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ERNS_TANGENTIAL_ZERO_CLOCK_SECTION_PRODUCES_ITS_SIMULTANEOUS_SMOOTH_SPATIAL_GRAM_SHIFT_AND_PRESCRIBED_MAXW_HC2A2DBFD13_M105
import TOD2_FORWARD_KN_ACTUAL_THE_REAL_METRIC_SHIFT_AND_DENSITIZED_CURVATURE_OF_A_POSITIVE_SPATIAL_NORMAL_ROOM_REMAIN_SMOOTH_POSITIVE_NATIVE_QUOTIENT_DATA_IN_THE_SAME_FORWARD_RECHART_M103
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive SpatialChartCovariance ChartCovariance PairedGeometry SpinClifford SwitchedFlux KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_one_original_Ernst_chart_and_its_spacelike_true_horizontal_section_produce_the_entire_nonstatic_dyonic_Gauss_equation_in_their_own_true_normal_coordinates_without_any_auxiliary_frame_curvature_Einstein_Maxwell_or_divergence_inputs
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
        let b:=fun z=>w z-V.angle t z
        let base:=knActualShiftedHorizontalBasis b
        let n:=fun z=>knActualMovingHorizontalVector base z (restMassTrueGraphNormal G z)
        let σ:=ginv∘π
        let J:=actualSpatialJacobian f
        let W:=knActualHorizontalBasisChange (fun i:Ix3=>base i.succ) (fun a i z=>J (σ z) a i)
        let k:=actualCoordinatePull f h
        let X':=fun y=> (J y)⁻¹ *ᵥ X (f y)
        let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
        let Gv:=registeredAngleMetric g U V.angle t
        let F₂:=readRealTwo (registeredAngleSecond U K V.angle t)
        let F₁:=readRealTwo (registeredAngleFirst U Φ F K V.angle t)
        let M:FourMatrix:=knActualNativeHorizontalSpinTetrad G x
        let elec(B:Cov2):=actualPairElectricWritten B x M
        let mag(B:Cov2):=actualPairMagneticWritten G B x M 1
        let q:=writtenAngleQFirst (U x) (Φ x) t
        let z:=writtenAngleQSecond (U x) t
        let N:=restMassTrueGraphLapse G x
        let Sh:=knActualNonlinearAmbientNormalShapeRow Gv W n
        let Kh:M3:=fun i j=>(Sh i j x+Sh j i x)/2
        V.angle t x=w x ∧ f 0=π x ∧ σ x=0 ∧ k 0=1 ∧
          (∀i j d,normCutSpatialPartial (fun y=>k y i j) 0 d=0) ∧
          actualHorizontalIntrinsicScalar k 0/2=
            sq3 (elec F₂)+sq3 (mag F₂)+(sq3 (elec F₁)+sq3 (mag F₁))+
            (matrixSq Kh-(∑i:Ix3,Kh i i)^2)/2-
            actualHorizontalIntrinsicDivergence k (fun y=>cross3 (X' y) (c' y)) 0-
            (N^2*sq3 (c' 0)+(dot3 (X' 0) (c' 0))^2)/4+
            dot3 (c' 0) (z.re • mag F₂+qRaw q.re q.im (elec F₁) (mag F₁)-z.im • elec F₂):=by
  intro U t D w G SR π ι h X Q hp
  obtain ⟨V,f,inv,mt,fs,fx,g0,_,jpos,k0,dk,frame,plus,room⟩:=
    kn_actual_one_raw_original_Ernst_chart_and_its_native_spacelike_zero_section_generate_one_electrovac_gauge_both_true_normal_coordinates_the_same_future_full_tetrad_and_every_metric_shift_and_bracket_on_a_common_open_neighborhood Ω g Er Φ F K P safe x hx hp
  let A:=registeredAngleMetric g U V.angle t
  let b:=fun z=>w z-V.angle t z
  let base:=knActualShiftedHorizontalBasis b
  let n:=fun z=>knActualMovingHorizontalVector base z (restMassTrueGraphNormal G z)
  let σ:E→SpaceModel:=(fun y:SpaceModel=>inv.symm y)∘π
  let J:=actualSpatialJacobian f
  let W:=knActualHorizontalBasisChange (fun i:Ix3=>base i.succ) (fun a i z=>J (σ z) a i)
  let k:=actualCoordinatePull f h
  let X':=fun y=>(J y)⁻¹ *ᵥ X (f y)
  let c':=fun y=>horizontalCurvatureDensityRead (actualHorizontalChartDensity k y) ((J y).transpose*Q (f y)*J y)
  let U₃: Set SpaceModel:=(ι∘f) ⁻¹' Ω ∩ (fun y=>(J y).det) ⁻¹' Set.Ioi 0
  have contJ(a i:Ix3):Continuous (fun y=>J y a i):=by
    let L: (SpaceModel→L[ℝ]SpaceModel)→L[ℝ]ℝ:=(PiLp.proj 2 (fun _:Ix3=>ℝ) a).comp (ContinuousLinearMap.apply ℝ SpaceModel (endUnitAxis i))
    have val:(fun y=>J y a i)=(fun y=>L (fderiv ℝ f y)):=funext (fun y=>actual_spatial_transfer_axis _ a i)
    rw [val]
    exact L.continuous.comp (fs.continuous_fderiv (by simp))
  have jcont:Continuous J:=continuous_pi (fun a=>continuous_pi (contJ a))
  have icont:Continuous ι:=continuous_iff_continuousAt.mpr fun y=>(rest_time_written_slice_hasFDerivAt 0 y).continuousAt
  have ou:IsOpen U₃:=(P.ernst.isOpen.preimage (icont.comp fs.continuous)).inter (isOpen_Ioi.preimage jcont.matrix_det)
  have zz:ι (π x)∈Ω:=(kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives Ω g Er Φ F K P safe x hx).1
  have zu:(0:SpaceModel)∈U₃:=⟨by change ι (f 0)∈Ω;rw [fx];exact zz,jpos⟩
  have ready(y:SpaceModel) (hy:y∈U₃):=kn_actual_one_original_Ernst_box_gives_joint_smoothness_of_its_own_zero_clock_spatial_metric_true_shift_and_measured_vertical_Maxwell_curvature_at_every_spacelike_event Ω g Er Φ F K P safe (f y) hy.1 (hp (f y) hy.1)
  obtain ⟨kh,xs,cs,pos⟩:=kn_actual_the_real_normal_spatial_metric_shift_and_curvature_fields_have_all_true_first_jets_and_positivity_throughout_the_original_positive_coordinate_window_without_any_new_coefficient_assumptions f fs U₃ h X Q (fun _ hq=>hq.2) (fun y hy=>(ready y hy).1) (fun y hy=>(ready y hy).2.1) (fun y hy=>(ready y hy).2.2.1) (fun y hy=>(ready y hy).2.2.2.1) (fun y hy=>hp (f y) hy.1)
  have inside:σ x∈U₃:=by rw [show σ x=0 from g0];exact zu
  have sd:ContDiffAt ℝ ∞ σ x:=room.self_of_nhds.2.1
  have su:∀ᶠ z in 𝓝 x,σ z∈U₃:=sd.continuousAt (ou.mem_nhds inside)
  obtain ⟨B,sub,oB,xb⟩:=mem_nhds_iff.mp (room.and su)
  have geo(y:E)(hy:y∈B):= (sub hy).1
  have maps(y:E)(hy:y∈B):σ y∈U₃:=(sub hy).2
  have hh: k (σ x)=1:=by rw [show σ x=0 from g0];exact k0
  have flat(d i j:Ix3):normCutSpatialPartial (fun y=>k y i j) (σ x) d=0:=by rw [show σ x=0 from g0];exact dk d i j
  have Mpos:0<(normFrameRows (actualHorizontalGaussFullFrame W n x)).transpose.det:=by rw [frame];exact plus
  have uni:=kn_actual_only_the_original_Ernst_room_its_native_positive_horizontal_Gram_original_shift_and_curvature_and_genuine_unit_normal_pay_the_entire_nonstatic_dyonic_Gauss_scalar_in_the_same_true_normal_chart Ω g Er Φ F K P safe V B oB (fun _ hz=>(geo _ hz).1) x xb U₃ ou k σ W n X' c' kh (fun y hy i j=>congrFun (congrFun (pos y hy).1 j) i) (fun y hy=>(pos y hy).2.2)
    (fun _ hz=>(geo _ hz).2.1.differentiableAt (by simp)) maps
    (fun _ hz i=>((geo _ hz).2.2.1 i).of_le (by simp))
    (fun _ hz=>(geo _ hz).2.2.2.1.differentiableAt (by simp))
    (fun _ hz=>(geo _ hz).2.2.2.2.2.2.2.2.1) hh flat
    (fun i=>((xs i).contDiffAt (ou.mem_nhds inside)).differentiableAt (by simp))
    (fun i=>((cs i).contDiffAt (ou.mem_nhds inside)).differentiableAt (by simp))
    (fun _ hz=>(geo _ hz).2.2.2.2.1) (fun _ hz=>(geo _ hz).2.2.2.2.2.2.1)
    (fun _ hz=>(geo _ hz).2.2.2.2.2.2.2.2.2.1)
    (fun _ hz=>(geo _ hz).2.2.2.2.2.2.2.2.2.2.1)
    (fun _ hz=>(geo _ hz).2.2.2.2.2.2.2.2.2.2.2)
    ((geo x xb).2.2.2.2.2.2.2.1) Mpos
  have gx:A x=G x:=by unfold A G registeredAngleMetric transformedPhysicalMetric;rw [mt]
  have lapse: -chartB A x (n x) (eAxis 0)=restMassTrueGraphLapse G x:=by
    rw [show chartB A x (n x) (eAxis 0)= -restMassTrueGraphLapse G x from (geo x xb).2.2.2.2.2.1,neg_neg]
  refine ⟨V,f,inv,mt,fx,g0,k0,fun i j d=>dk d i j,?_⟩
  let Jₘ:FourMatrix:=(normFrameRows (actualHorizontalGaussFullFrame W n x)).transpose
  let Eₘ(B:Cov2):=actualPairElectricWritten B x Jₘ
  let Bₘ(B:Cov2):=actualPairMagneticWritten A B x Jₘ 1
  let Fₘ₁:=readRealTwo (registeredAngleFirst U Φ F K V.angle t)
  let Fₘ₂:=readRealTwo (registeredAngleSecond U K V.angle t)
  let Sₘ:=knActualNonlinearAmbientNormalShapeRow A W n
  let Hₘ:M3:=fun i j=>(Sₘ i j x+Sₘ j i x)/2
  let zₘ:=writtenAngleQSecond (U x) t
  let qₘ:=writtenAngleQFirst (U x) (Φ x) t
  have jₘ:Jₘ=knActualNativeHorizontalSpinTetrad G x:=frame
  have eₘ(B:Cov2):Eₘ B=actualPairElectricWritten B x (knActualNativeHorizontalSpinTetrad G x):=by
    change actualPairElectricWritten B x Jₘ=_
    rw [jₘ]
  have bₘ(B:Cov2):Bₘ B=actualPairMagneticWritten G B x (knActualNativeHorizontalSpinTetrad G x) 1:=by
    change sameNormalElectric (Jₘ.transpose*physicalPointDual (A x) (B x) 1*Jₘ)=sameNormalElectric ((knActualNativeHorizontalSpinTetrad G x).transpose*physicalPointDual (G x) (B x) 1*knActualNativeHorizontalSpinTetrad G x)
    rw [jₘ,gx]
  change actualHorizontalIntrinsicScalar k (σ x)/2=
    sq3 (Eₘ Fₘ₂)+sq3 (Bₘ Fₘ₂)+(sq3 (Eₘ Fₘ₁)+sq3 (Bₘ Fₘ₁))+
    (matrixSq Hₘ-(∑i:Ix3,Hₘ i i)^2)/2-actualHorizontalIntrinsicDivergence k (fun y=>cross3 (X' y) (c' y)) (σ x)-
    ((-chartB A x (n x) (eAxis 0))^2*sq3 (c' (σ x))+(dot3 (X' (σ x)) (c' (σ x)))^2)/4+
    dot3 (c' (σ x)) (zₘ.re • Bₘ Fₘ₂+qRaw qₘ.re qₘ.im (Eₘ Fₘ₁) (Bₘ Fₘ₁)-zₘ.im • Eₘ Fₘ₂) at uni
  simp only [show σ x=0 from g0,lapse,eₘ,bₘ] at uni
  exact uni
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_original_Ernst_chart_and_its_spacelike_true_horizontal_section_produce_the_entire_nonstatic_dyonic_Gauss_equation_in_their_own_true_normal_coordinates_without_any_auxiliary_frame_curvature_Einstein_Maxwell_or_divergence_inputs
