import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_KILLING_ONE_FORM_R10
import TOD2_REALIZATION_KN_OFFSHELL_TRUE_DENSITY_ETA_CURL_R7

/-! The original dT♭ is the actual coordinate exterior derivative
of the same original metric. No imposed curvature or Einstein
equation is used to identify the seed Killing two-form. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_complex_T0_first_read
    (a β:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) (i j:KIx) :
    DifferentiableAt ℝ (fun z=>knWrittenT0 a β z j) y ∧
      dSlot (fun z=>knWrittenT0 a β z j) y i=
        2*knCot 1 i*knWrittenDensityEta a y j+
        knWrittenTScalar β y*dSlot (fun z=>knWrittenDensityEta a z j) y i := by
  obtain ⟨T,Tj⟩ := kn_actual_T_scalar_written_derivative β y i
  have D := (kn_actual_written_density_eta_first a y r0 i j).1
  refine ⟨(differentiableAt_const _).add (T.mul D),?_⟩
  have H : dSlot (fun z=> -knCot 0 j+knWrittenTScalar β z*knWrittenDensityEta a z j) y i=
      dSlot (fun _=> -knCot 0 j) y i+dSlot (fun z=>knWrittenTScalar β z*knWrittenDensityEta a z j) y i :=
    dSlot_add i (differentiableAt_const _) (T.mul D)
  unfold knWrittenT0
  rw [H,dSlot_mul i T D,Tj]
  simp [dSlot]

theorem kn_actual_written_T0_exterior_complex
    (a β:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) (i j:KIx) :
    let U := knWrittenComplexU a y
    let P := actualKNWrittenPencil a y i j
    let C := knWedge (knCot 1) (knEta a (-axisRead 2 y)) i j
    EMClassification.Tod3.StationaryTransform.dOne (dChartOne (knWrittenT0 a β) y) i j=
      2*knWrittenComplexDensity a y*C -knWrittenTScalar β y*(star U*P+U*star P) := by
  let D := knWrittenComplexDensity a y
  let T := knWrittenTScalar β y
  let C := knWedge (knCot 1) (knEta a (-axisRead 2 y)) i j
  let u := knWrittenComplexU a y
  let p := actualKNWrittenPencil a y i j
  have E := kn_actual_written_density_eta_curl a y r0 i j
  have Q : EMClassification.Tod3.StationaryTransform.dOne (dChartOne (knWrittenT0 a β) y) i j=
      2*D*C+T*EMClassification.Tod3.StationaryTransform.dOne (dChartOne (knWrittenDensityEta a) y) i j := by
    unfold EMClassification.Tod3.StationaryTransform.dOne dChartOne
    rw [(kn_actual_complex_T0_first_read a β y r0 i j).2,(kn_actual_complex_T0_first_read a β y r0 j i).2]
    unfold C D T knWedge knWrittenDensityEta
    rw [kn_actual_written_eta_read_positive_angle,kn_actual_written_eta_read_positive_angle]
    ring
  change EMClassification.Tod3.StationaryTransform.dOne (dChartOne (knWrittenT0 a β) y) i j=2*D*C-T*(star u*p+u*star p)
  rw [Q,E]
  ring

theorem kn_actual_original_Killing_exterior_is_true_re
    (P:Parameters) (M1:P.M=1) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P))
    (i j:KIx) :
    writtenZetaExterior (writtenStationaryY (actualKNWrittenMetric P)) y i j=
      (EMClassification.Tod3.StationaryTransform.dOne (dChartOne (knWrittenT0 P.spin P.charge) y) i j).re := by
  let O := actualKNPositiveOrientationBox (outer P)
  have Oo : IsOpen O := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have r0 := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have H (j:KIx) :
      (fun z=>writtenStationaryY (actualKNWrittenMetric P) z j)=ᶠ[𝓝 y]
      (fun z=>(knWrittenT0 P.spin P.charge z j).re) :=
    (show ∀ᶠ z in 𝓝 y,z∈O from Oo.mem_nhds hy).mono fun z hz=>
      kn_actual_T_zero_is_true_lowered_stationary P M1 z hz j
  have B (i j:KIx) :
      chartPartial (fun z=>writtenStationaryY (actualKNWrittenMetric P) z j) y i=
      (dSlot (fun z=>knWrittenT0 P.spin P.charge z j) y i).re := by
    have R := kn_actual_written_complex_re_derivative _ y i
      (kn_actual_complex_T0_first_read P.spin P.charge y r0 i j).1
    unfold chartPartial at R ⊢
    rwa [(H j).fderiv_eq]
  unfold writtenZetaExterior chartOnePartial EMClassification.Tod3.StationaryTransform.dOne dChartOne
  rw [B,B,Complex.sub_re]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_complex_T0_first_read
#print axioms EMClassification.KNConverse.kn_actual_written_T0_exterior_complex
#print axioms EMClassification.KNConverse.kn_actual_original_Killing_exterior_is_true_re
