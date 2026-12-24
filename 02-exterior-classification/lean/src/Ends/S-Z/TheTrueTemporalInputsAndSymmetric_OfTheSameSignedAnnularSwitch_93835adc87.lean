import C30RSeatEndsTheSameActuallyInstalledPhysicalDoubleReadsItsNonlinearCutoffAndFirstMetricJetInEveryTrueRescaledTransitionRoomR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {B I J L:Type*} [TopologicalSpace B] {d:B→ℝ} {S:Set ℝ}
variable {C:ActualPhysicalDoubleChartCover d I SpaceModel}


/-- All three statements refer to the actual chosen signed filling at this
same event, not to independent Lorentz frames on another double. -/
theorem the_true_receiving_switch_has_temporal_raw_and_model_matrices_and_the_actual_installed_tensor_is_symmetric_in_its_original_rescaled_foliated_coframe
  (W:C30RTod5PhysicalRawAndModelSource C S J L)(j:J)(l:L)(lj:W.kind j=.switch l)
  (s:ℝ)(ss:s∈S)(p:ActualFillingDouble d)(hp:p∈W.room j)
  (P:Matrix Ix4 Ix4 ℝ)(pu:IsUnit P.det)(pt:P 0 0≠0)(px:∀i:Ix3,P 0 i.succ=0):
  let y:=C.chart (W.home j) p
  let g:=W.G j s y
  let m:=W.M j s y
  let f:=W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j) y
  let pull:=fun a:Matrix Ix4 Ix4 ℝ=>P.transpose*a*P
  pull g∈genuineTemporalTerminalMatrixRoom ∧ pull m∈genuineTemporalTerminalMatrixRoom ∧ (pull f).transpose=pull f:=by
 intro y g m f pull
 have raw:(W.kind j).hasRaw:=by rw [lj];trivial
 have lab:(W.kind j).modelLabel=some l:=by rw [lj];rfl
 obtain ⟨gd,gS,E,gt⟩:=W.rawFrame j raw s ss p hp
 obtain ⟨⟨md,mS,F,mt⟩,tm⟩:=W.modelTemporal j l lab s ss p hp
 have tg:=W.rawAnnularClock j l lj s ss p hp
 have room(a:Matrix Ix4 Ix4 ℝ)(dn:a.det<0)(ti:(a⁻¹) 0 0<0):pull a∈genuineTemporalTerminalMatrixRoom:=by
   have det:(pull a).det=P.det^2*a.det:=by simp [pull,Matrix.det_mul,Matrix.det_transpose];ring
   have neg:(pull a).det<0:=det ▸ mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp pu)) dn
   have get:=c30rTod5_the_actual_radial_and_angular_scaled_chart_preserves_temporality_with_its_true_time_unit a (pull a) P (P 0 0) pt (isUnit_iff_ne_zero.mpr dn.ne) (isUnit_iff_ne_zero.mpr neg.ne) pu rfl rfl px
   exact ⟨neg,get.2.mp ti⟩
 refine ⟨room g gd tg,room m md tm,?_⟩
 have actual:=c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
     g m (W.cut j y) (W.cutBounds j l lj p hp) (isUnit_iff_ne_zero.mpr gd.ne) (isUnit_iff_ne_zero.mpr md.ne) gS mS tg tm E F gt mt
 have exactf:f=c30rTod5GenuineNativeTemporalCutoff g m (W.cut j y):=by
   have h:=W.actual_physical_filling_reads_its_written_home s ss j p hp
   rw [C30RTod5PhysicalRawAndModelSource.tensor,lj] at h;exact h
 have fs:f.transpose=f:=exactf ▸ actual.2.2.2.1
 simp only [pull,Matrix.transpose_mul,Matrix.transpose_transpose,fs,Matrix.mul_assoc]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_receiving_switch_has_temporal_raw_and_model_matrices_and_the_actual_installed_tensor_is_symmetric_in_its_original_rescaled_foliated_coframe
