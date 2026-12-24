import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_STATIONARY_PULL_SMOOTH_FIELDS_R2
import TOD2_NORM_ACTUAL_EINSTEINMAXWELL_ANY_REGULAR_WRITTEN_CHART_R2
import TOD2_NORM_ACTUAL_EINSTEINMAXWELL_OPEN_GERM_R3
import TOD4_ACTUAL_LORENTZ_HODGE_SQUARE_R5

/-! The actual physical Einstein–Maxwell equations on the real
original stationary tube in the unnormalized written coordinates. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open EMClassification.Tod3.ChartCovariance
open scoped Manifold ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

omit [IsManifold STModel ∞ M] in
theorem norm_actual_original_coordTensor_alternates (F:MetricField M) (A:IsAlternating F)
    (p:M) (z:SpaceTimeModel) :
    (coordTensor F p z).transpose= -(coordTensor F p z) := by
  let q := (extChartAt STModel p).symm z
  let D := mfderiv STModel STModel (extChartAt STModel p).symm z
  ext i j
  let u:=D (eAxis i)
  let v:=D (eAxis j)
  have Q := A q (u+v)
  rw [show F q (u+v)=F q u+F q v from map_add (F q) u v] at Q
  simp only [_root_.add_apply] at Q
  rw [map_add (F q u) u v,map_add (F q v) u v] at Q
  change F q v u= -(F q u v)
  linarith only [Q,A q u,A q v]

omit [IsManifold STModel ∞ M] in
theorem norm_actual_original_coordTensor_metric_symmetric_of_signature
    (g:MetricField M) (hL:LorentzSignature g) (p:M) (z:SpaceTimeModel) :
    (coordTensor g p z).transpose=coordTensor g p z := by
  ext i j
  calc
    _=chartB (coordTensor g p) z (eAxis j) (eAxis i) := (chartB_axes _ _ _ _).symm
    _=chartB (coordTensor g p) z (eAxis i) (eAxis j) := chartB_symm g hL p z _ _
    _=_ := chartB_axes _ _ _ _

theorem norm_actual_original_coordTensor_metric_det_negative
    (g:MetricField M) (hL:LorentzSignature g) (p:M) (z:SpaceTimeModel)
    (Z:z∈(extChartAt STModel p).target) : (coordTensor g p z).det<0 := by
  obtain ⟨A,U,Eq⟩ := actualWrittenLorentz_frame g hL p Z
  have P : 0<A.det^2 := sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp U)
  rw [Eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
  nlinarith only [P]

set_option maxHeartbeats 2700000 in
theorem ClassificationInput.norm_actual_original_written_tail_is_same_electrovac
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∀z:SpaceTimeModel,R<‖normOriginalRestDensitySpatialCL z‖→
      EinsteinMaxwellAt (H.normRealTailWrittenTensor H.g) (H.normRealTailWrittenTensor H.F) z := by
  obtain ⟨R,RH,Floor⟩ := H.tailSpatial_floor
  refine ⟨R,RH,fun z Z=>?_⟩
  let D:=normOriginalTailFrame.symm
  let U:={x:SpaceTimeModel|R<‖normOriginalRestDensitySpatialCL x‖}
  let p:=H.tailSweep (D z)
  let e:=extChartAt STModel p
  let A:=H.tailSweep ∘ D
  let V:=U ∩ A ⁻¹' e.source
  let Y:=H.normRealTailChart p
  have Uo : IsOpen U := isOpen_lt continuous_const normOriginalRestDensitySpatialCL.continuous.norm
  have Acont : ContinuousOn A U := by
    intro y Y
    have D':ContinuousAt (D:SpaceTimeModel→ℝ×SpaceModel) y:=D.continuous.continuousAt
    have L : H.R<‖(D y).2‖ := by
      rw [norm_original_tail_frame_symm_space_reads_native_projection]
      exact RH.trans_lt Y
    have Yc := (H.norm_actual_original_selected_tailSweep_continuousAt (D y) L).comp D'
    exact Yc.continuousWithinAt
  have Vo : IsOpen V := Acont.isOpen_inter_preimage Uo (isOpen_extChartAt_source p)
  have X : z∈V := ⟨Z,mem_extChartAt_source p⟩
  have By (y:SpaceTimeModel) (Y:y∈V) : R<‖(D y).2‖ := by
    rw [norm_original_tail_frame_symm_space_reads_native_projection]
    exact Y.1
  have FY (y:SpaceTimeModel) (Y:y∈V) : H.R<‖(D y).2‖ := RH.trans_lt (By y Y)
  have YS : ContDiffOn ℝ ∞ Y V := fun y X=>
    (H.norm_real_tailChart_CTop p y (FY y X) X.2).contDiffWithinAt
  have YY : MapsTo Y V e.target := fun _ X=>e.map_source X.2
  have J0 (y:SpaceTimeModel) (X:y∈V) : IsUnit (actualChartJacobian Y y).det := by
    have C : (actualChartJacobian Y y)=fluxTransferMatrix (fderiv ℝ Y y) := by
      ext i j
      exact (actual_axis_jacobian Y y
        ((YS.contDiffAt (Vo.mem_nhds X)).differentiableAt (by simp)) i j).trans
          (fluxTransferMatrix_apply (fderiv ℝ Y y) i j).symm
    rw [C]
    exact isUnit_iff_ne_zero.mpr (H.norm_real_tailChart_matrix_nonsingular p y (FY y X)
      (Floor _ (By y X)) X.2)
  have GG (Q:MetricField M) (QT:StationaryTensor H.flow Q) :
      EqOn (H.normRealTailWrittenTensor Q) (actualCoordinatePull Y (coordTensor Q p)) V := by
    intro y X
    have C : (actualChartJacobian Y y)=fluxTransferMatrix (fderiv ℝ Y y) := by
      ext i j
      exact (actual_axis_jacobian Y y
        ((YS.contDiffAt (Vo.mem_nhds X)).differentiableAt (by simp)) i j).trans
          (fluxTransferMatrix_apply (fderiv ℝ Y y) i j).symm
    unfold actualCoordinatePull
    rw [C]
    exact H.norm_real_tailChart_matrix_pull Q QT p y (FY y X) X.2
  apply (norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs V Vo _ _ _ _
    (GG H.g H.metric_stationary) (GG H.F H.field_stationary) z X).mpr
  exact norm_actual_EinsteinMaxwell_pulls_through_any_regular_written_chart
    (coordTensor H.g p) (coordTensor H.F p) Y V e.target Vo (isOpen_extChartAt_target p) YS YY J0
    (fun i j=>H.g_smooth p (eAxis i) (eAxis j)) (fun i j=>H.F_smooth p (eAxis i) (eAxis j))
    (norm_actual_original_coordTensor_metric_symmetric_of_signature H.g H.lorentz p)
    (fun y _=>norm_actual_original_coordTensor_alternates H.F H.F_alt p y)
    (norm_actual_original_coordTensor_metric_det_negative H.g H.lorentz p) (H.equations p) z X

end
end EMClassification
#print axioms EMClassification.norm_actual_original_coordTensor_metric_det_negative
#print axioms EMClassification.ClassificationInput.norm_actual_original_written_tail_is_same_electrovac

