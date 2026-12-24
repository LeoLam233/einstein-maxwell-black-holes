import TOD2_FORWARD_KN_ACTUAL_THE_CORRECTED_HORIZONTAL_SHAPE_IS_THE_ACTUAL_SYMMETRIC_SECOND_FORM_OF_A_GENUINE_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_H845831368D_M100
import integration_tod3.RestActualOriginalGraphTimeShear
import integration_tod3.RestActualTrueHarmonicSlice
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci StationaryRotation StationaryTransform StationaryPrimitive ChartCovariance KNConverse PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0):
    let U:=originalU Er
    let t:=Real.pi/2
    let D:=registeredAngleD U t
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _=>w) t
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U K
    let π:=restActualGraphProjection
    let ι:=restTimeWrittenSlice 0
    ∀z∈Ω,ι (π z)∈Ω ∧ G (ι (π z))=G z ∧
      restMassPhysicalSpatialBlock G (ι (π z))=restMassPhysicalSpatialBlock G z ∧
      actualRecoveryTrueProductShift G (ι (π z))=actualRecoveryTrueProductShift G z ∧ C (ι (π z))=C z:=by
  intro U t D w G C π ι z hz
  let y:=ι (π z)
  have eq:y=z+(-(z 0)) • eAxis 0:=by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [show y 0=(0:ℝ) from (rest_time_written_slice_reads 0 (π z) 0).1]
      change 0=z 0+(-(z 0))*(1:ℝ);ring
    · rw [show y j.succ=π z j from (rest_time_written_slice_reads 0 (π z) j).2]
      change z j.succ=z j.succ+(-(z 0))*(if j.succ=0 then 1 else 0)
      simp
  have proj:y=gaugeTimeProjection (axisRead 0) (eAxis 0) z:=by
    rw [eq,gaugeTimeProjection_slot]
    change z+(-(z 0)) • eAxis 0=z-(z 0) • eAxis 0
    rw [neg_smul,sub_eq_add_neg]
  have hy:y∈Ω:=proj.symm ▸ P.ernst.project z hz
  have ste:translationInvariantOn (eAxis 0) U Ω:=by
    intro s v hv hvs
    change (1-Er _)/2=(1-Er v)/2
    rw [P.ernst.ernstStationary s v hv hvs]
  have std:translationInvariantOn (eAxis 0) D Ω:=by
    intro s v hv hvs;exact congrArg (fun u=>Complex.normSq (chiAngle u t)) (ste s v hv hvs)
  have stw(i:Ix4):translationInvariantOn (eAxis 0) (fun v=>w v i) Ω:=by
    intro s v hv hvs
    refine Fin.cases ?_ (fun j=>?_) i
    · exact congrArg (fun r:ℝ=>1-r) (std s v hv hvs)
    · exact congrArg₂ (fun a b:ℝ=>a*b)
        (congrArg₂ (fun a b:ℝ=> -(a/(1+b))) (std s v hv hvs) (P.gStationary 0 0 s v hv hvs))
        (P.gStationary 0 j.succ s v hv hvs)
  have ws:∀i,ContDiffOn ℝ ∞ (fun v=>w v i) Ω:=(actual_recovery_original_Ernst_time_rows_and_the_three_spatial_curls_determine_the_entire_prescribed_primitive Ω g Er Φ F K P (fun v hv=>(safe v hv).ne')).1
  have ident {A:Type} (a:E→A) (sta:translationInvariantOn (eAxis 0) a Ω):a y=a z:=by
    rw [eq];exact sta _ z hz (eq ▸ hy)
  have sameg:g y=g z:=by ext i j;exact ident _ (P.gStationary i j)
  have samew:w y=w z:=funext (fun i=>ident _ (stw i))
  have field:G y=G z:=by
    change actualRankMetric (g y) stationTime (w y) (D y)=actualRankMetric (g z) stationTime (w z) (D z)
    rw [sameg,samew,ident _ std]
  have dcoef(i:Ix4):fderiv ℝ (fun v=>w v i) y=fderiv ℝ (fun v=>w v i) z:=
    ident _ (actual_translationInvariant_fderiv (eAxis 0) (fun v=>w v i) Ω P.ernst.isOpen (stw i)
      ((ws i).differentiableOn (by simp)))
  have base:K y=K z:=by funext i j;exact ident _ (P.ernst.Hstationary i j)
  have theta:registeredPrimitiveTheta U K 0 y=registeredPrimitiveTheta U K 0 z:=by
    funext i j
    simp only [registeredPrimitiveTheta,thetaForm,registeredPrimitiveChi,scaleForm,ident _ ste,base]
  have spatial:C y=C z:=by
    ext i j
    change realExteriorChart w y i.succ j.succ-(registeredPrimitiveTheta U K 0 y i.succ j.succ).re=
      realExteriorChart w z i.succ j.succ-(registeredPrimitiveTheta U K 0 z i.succ j.succ).re
    simp only [realExteriorChart,chartPartial,dcoef,theta]
  refine ⟨hy,field,?_,?_,spatial⟩
  · change Matrix.of (fun i j:Ix3=>G y i.succ j.succ)=Matrix.of (fun i j:Ix3=>G z i.succ j.succ)
    rw [field]
  · unfold actualRecoveryTrueProductShift restMassTrueGraphNormal restMassTrueGraphLapse
    change -(Real.sqrt (-((G y)⁻¹ 0 0)))⁻¹ • actualRecoveryTrueSpatialPart _=_
    rw [field]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_original_Ernst_chart_projects_every_event_into_its_own_zero_clock_section_and_has_exactly_the_same_projected_native_metric_shift_and_measured_curvature_there_including_the_true_gauge_first_derivatives
