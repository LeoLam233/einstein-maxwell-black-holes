import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3
import C30RTod5TheActualFourDimensionalBarrierMeanIsASmoothFunctionOfItsOwnPressureAdmissibleFirstJetR2
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev ActualNativeSwitchArg := (Matrix Ix4 Ix4 ℝ)×((Matrix Ix4 Ix4 ℝ)×ℝ)
abbrev ActualNativeSwitchJet := ActualNativeSwitchArg×(Ix4→ActualNativeSwitchArg)
abbrev ActualNativeMetricJet := (Matrix Ix4 Ix4 ℝ)×(Ix4→Matrix Ix4 Ix4 ℝ)

def genuineTemporalTerminalMatrixRoom : Set (Matrix Ix4 Ix4 ℝ):={G|G.det<0 ∧ (G⁻¹) 0 0<0}
def genuineTemporalTerminalSwitchRoom : Set ActualNativeSwitchArg:=
  genuineTemporalTerminalMatrixRoom ×ˢ (genuineTemporalTerminalMatrixRoom ×ˢ Set.univ)
def genuineTemporalTerminalSwitch (v:ActualNativeSwitchArg):Matrix Ix4 Ix4 ℝ:=
  c30rTod5GenuineNativeTemporalCutoff v.1 v.2.1 v.2.2
def genuineTemporalTerminalSwitchFirstJet (v:ActualNativeSwitchJet):ActualNativeMetricJet:=
  (genuineTemporalTerminalSwitch v.1,fun i=>fderiv ℝ genuineTemporalTerminalSwitch v.1 (v.2 i))

private theorem matrixReader (i j:Ix4): ContDiff ℝ ∞ (fun G:Matrix Ix4 Ix4 ℝ=>G i j):=by
  let r:Matrix Ix4 Ix4 ℝ→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
  let c:(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  exact (c.comp r).contDiff

theorem the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room:
    IsOpen genuineTemporalTerminalMatrixRoom ∧ IsOpen genuineTemporalTerminalSwitchRoom ∧
    ContDiffOn ℝ ∞ genuineTemporalTerminalSwitch genuineTemporalTerminalSwitchRoom ∧
    ContDiffOn ℝ ∞ genuineTemporalTerminalSwitchFirstJet (genuineTemporalTerminalSwitchRoom ×ˢ univ) :=by
  let V:Set (Matrix Ix4 Ix4 ℝ):={G|G.det<0}
  have detS:ContDiff ℝ ∞ (fun G:Matrix Ix4 Ix4 ℝ=>G.det):=contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn _ id (fun i j=>(matrixReader i j).contDiffOn))
  have vo:IsOpen V:=isOpen_lt detS.continuous continuous_const
  have invS:ContDiffOn ℝ ∞ (fun G:Matrix Ix4 Ix4 ℝ=>G⁻¹ 0 0) V:=
    actualMatrix_inverse_coefficient_contDiffOn V id (fun i j=>(matrixReader i j).contDiffOn) (fun G a=>(show G.det<0 from a).ne) 0 0
  have mo:IsOpen genuineTemporalTerminalMatrixRoom:=by
    rw [isOpen_iff_mem_nhds]
    intro G h
    have inV:G∈V:=h.1
    filter_upwards [vo.mem_nhds inV,(invS.continuousOn.continuousAt (vo.mem_nhds inV)).eventually (gt_mem_nhds h.2)] with z hz hi
    exact ⟨hz,hi⟩
  have op:IsOpen genuineTemporalTerminalSwitchRoom:=mo.prod (mo.prod isOpen_univ)
  let O:=genuineTemporalTerminalSwitchRoom
  have fs:ContDiffOn ℝ ∞ genuineTemporalTerminalSwitch O:=by
    apply contDiffOn_pi.mpr;intro i;apply contDiffOn_pi.mpr;intro j
    apply c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns O
      Prod.fst (fun v:ActualNativeSwitchArg=>v.2.1) (fun v=>v.2.2)
    · exact (contDiff_snd.comp contDiff_snd).contDiffOn
    · exact fun k l=>((matrixReader k l).comp contDiff_fst).contDiffOn
    · exact fun k l=>((matrixReader k l).comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    · exact fun _ h=>h.1.1.ne
    · exact fun _ h=>h.2.1.1.ne
    · exact fun _ h=>h.1.2
    · exact fun _ h=>h.2.1.2
  let J:=O ×ˢ (univ:Set (Ix4→ActualNativeSwitchArg))
  have dirs(i:Ix4):ContDiffOn ℝ ∞ (fun z:ActualNativeSwitchJet=>z.2 i) J:=
    ((show (Ix4→ActualNativeSwitchArg)→L[ℝ]ActualNativeSwitchArg from ContinuousLinearMap.proj i).contDiff.comp contDiff_snd).contDiffOn
  have columns:ContDiffOn ℝ ∞ (fun z:ActualNativeSwitchJet=>fun k:Ix4=>fderiv ℝ genuineTemporalTerminalSwitch z.1 (z.2 k)) J:=by
    apply contDiffOn_pi.mpr;intro k;apply contDiffOn_pi.mpr;intro i;apply contDiffOn_pi.mpr;intro j
    let u:Matrix Ix4 Ix4 ℝ→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
    let v:(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
    let h:=v.comp u
    have cs:ContDiffOn ℝ ∞ (h∘genuineTemporalTerminalSwitch) O:=h.contDiff.comp_contDiffOn fs
    have applied : ContDiffOn ℝ ∞ (fun z:ActualNativeSwitchJet=>fderiv ℝ (h∘genuineTemporalTerminalSwitch) z.1 (z.2 k)) J :=
      (((cs.fderiv_of_isOpen op (m:=∞) (by simp)).comp contDiffOn_fst
        (show MapsTo Prod.fst J O from fun _ h0=>h0.1))).clm_apply (dirs k)
    refine applied.congr (fun z hz=>?_)
    have d:HasFDerivAt genuineTemporalTerminalSwitch (fderiv ℝ genuineTemporalTerminalSwitch z.1) z.1:=
      ((fs.contDiffAt (op.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have e : fderiv ℝ (h∘genuineTemporalTerminalSwitch) z.1=h.comp (fderiv ℝ genuineTemporalTerminalSwitch z.1):=(h.hasFDerivAt.comp z.1 d).fderiv
    exact (congrArg (fun q:ActualNativeSwitchArg→L[ℝ]ℝ=>q (z.2 k)) e).symm
  refine ⟨mo,op,fs,?_⟩
  exact (fs.comp contDiffOn_fst (show MapsTo Prod.fst J O from fun _ h=>h.1)).prodMk columns

theorem the_actual_original_ADM_switch_is_identically_its_same_model_at_equal_endpoints_for_every_cutoff_value
    (G:Matrix Ix4 Ix4 ℝ)(χ:ℝ)(u:IsUnit G.det)(sym:G.transpose=G)(negative:(G⁻¹) 0 0<0)
    (J:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (real:∀a b,actualFillingPair4 G a b=graphMinkowskiPair (J a) (J b)):
    c30rTod5GenuineNativeTemporalCutoff G G χ=G:=by
  obtain ⟨_,_,_,eq⟩:=c30rTod5_the_actual_raw_temporal_tensor_recovers_its_own_squared_lapse_spatial_gram_and_shift_for_cutoff G u sym negative J real
  have l:c30rTod5NativeTemporalEndpointMixedSquaredLapse G G χ=c30rTod5NativeTemporalEndSquaredLapse G:=by
    unfold c30rTod5NativeTemporalEndpointMixedSquaredLapse;ring
  have h:c30rTod5NativeTemporalEndpointMixedGram G G χ=actualFillingAdaptedSpatialMetric G:=by
    unfold c30rTod5NativeTemporalEndpointMixedGram
    rw [←add_smul,sub_add_cancel,one_smul]
  have b:c30rTod5NativeTemporalEndpointMixedShift G G χ=actualFillingReadOriginalADMShift G:=by
    funext k;unfold c30rTod5NativeTemporalEndpointMixedShift;ring
  rw [c30rTod5GenuineNativeTemporalCutoff,l,h,b]
  exact eq.symm

#print axioms the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
#print axioms the_actual_original_ADM_switch_is_identically_its_same_model_at_equal_endpoints_for_every_cutoff_value
end
end EMClassification.C30RSeatEnds
