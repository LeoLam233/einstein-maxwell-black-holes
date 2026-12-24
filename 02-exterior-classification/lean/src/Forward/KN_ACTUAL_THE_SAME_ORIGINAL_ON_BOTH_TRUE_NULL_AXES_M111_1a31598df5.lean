import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_EDGE_OWNS_ALL_FOUR_TRUE_FARADAY_AND_CORRECTED_KOMAR_COMPONENTS_HAVE_ONE_SMOOTH_ORIGINAL_CHAMBER_WITH_ZERO_NORMAL_ANGULAR_TRACE_ON_THE_SAME_TWO_NULL_AXES_M108
import TOD2_FORWARD_KN_ACTUAL_ONE_GENUINE_PHYSICAL_BIFURCATION_CHAMBER_SIMULTANEOUSLY_CONTINUES_ITS_MARKED_ERNST_AND_CHARGE_AND_THE_PHASED_FARADAY_AN_H982C740C80_M108
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 Tod3.Recovery Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel
theorem ClassificationInput.kn_actual_the_original_bifurcating_label_carries_the_actual_ADM_retimed_corrected_Komar_pair_and_the_genuine_Hodge_duality_phased_Faraday_pair_in_one_smooth_side_room_with_both_true_null_angular_traces_zero
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (hP:l.point∈H.HplusClosed) (hM:l.point∈H.HminusClosed) (θ:ℝ):
    let p:=l.point
    let χ:=extChartAt STModel p
    let z:=χ p
    let α:=A.a⁻¹
    let ap:=inv_pos.mpr A.a0
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion reg A.orientation
    let ar:=fun q=>α*A.electric q
    let br:=fun q=>α*A.magnetic q
    let Fθ:=actualRecoveryUnrotateTensor H.F (actualOrientedDual A.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Dθ:=actualOrientedDual A.orientation H.g Fθ
    let KR:=knActualPhysicalCorrectedRealTwo H' o' ar br
    let KI:=actualCorrectedTwistTwo H' o' ar br
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>B y i j) W ∧
        ContDiffOn ℝ ∞ (fun y=>L y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>Li y i j) W) ∧
      (∀ᶠ q in 𝓝 p,q∈side → χ q∈W →
        F (χ q)=coordTensor Fθ p (χ q) ∧ B (χ q)=coordTensor Dθ p (χ q) ∧
        L (χ q)=coordTensor KR p (χ q) ∧
        Li (χ q)=coordTensor KI p (χ q)) ∧
      let Y:=OriginalCornerTransversePlane D.axis
      let J:=fun v:Y=>z+D.frame (D.timeActualLip v,D.spatialActualLip v)
      writtenGenerator H.flow p z∈(fderiv ℝ J 0).range ∧
      (∀v:Y,v≠0→0<chartB (coordTensor H.g p) z (fderiv ℝ J 0 v) (fderiv ℝ J 0 v)) ∧
      ∀h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ)),∀u:Y,
        let n:=D.nativeCornerSheetNullAxis h 0
        let v:=fderiv ℝ J 0 u
        chartB F z n v=0 ∧ chartB B z n v=0 ∧ chartB L z n v=0 ∧ chartB Li z n v=0:=by
  intro p χ z α ap H' reg o' ar br Fθ Dθ KR KI
  obtain ⟨D,side,W,F,B,L,Li,os,pc,sub,germ,ow,pw,wχ,sm,raw,T,sp,zero⟩:=H.kn_actual_on_the_identical_original_label_the_true_spacetime_Faraday_and_corrected_complex_Killing_tensors_have_their_own_smooth_one_sided_representatives_with_zero_mixed_trace_at_the_same_two_physical_null_axes_and_all_genuine_angles A l hP hM
  let RF:Cov2:=fun y i j=>Real.cos θ*F y i j-Real.sin θ*B y i j
  let RD:Cov2:=fun y i j=>Real.sin θ*F y i j+Real.cos θ*B y i j
  let RL:Cov2:=fun y i j=>α*L y i j
  let RI:Cov2:=fun y i j=>α*Li y i j
  have kret:KR=(fun x=>α • knActualPhysicalCorrectedRealTwo H A.orientation A.electric A.magnetic x):=
    funext (kn_actual_the_true_retiming_of_the_original_input_scales_the_written_uncontracted_corrected_real_Killing_form_on_the_whole_spacetime_with_no_exception_for_stationary_fixed_points H A α ap)
  have iret:KI=(fun x=>α • actualCorrectedTwistTwo H A.orientation A.electric A.magnetic x):=
    funext (kn_actual_the_retimed_original_Killing_field_and_its_actual_first_order_electric_and_magnetic_potentials_give_the_genuine_corrected_twist_two_form_one_power_of_the_same_clock H A α ap)
  refine ⟨D,side,W,RF,RD,RL,RI,os,pc,sub,germ,ow,pw,wχ,?_,?_,T,sp,?_⟩
  · intro i j
    obtain ⟨u,v,r,t⟩:=sm i j
    exact ⟨(contDiffOn_const.mul u).sub (contDiffOn_const.mul v),(contDiffOn_const.mul u).add (contDiffOn_const.mul v),contDiffOn_const.mul r,contDiffOn_const.mul t⟩
  · have near:χ.source∈𝓝 p:=(show IsOpen χ.source from isOpen_extChartAt_source p).mem_nhds (show p∈χ.source from mem_extChartAt_source p)
    filter_upwards [raw,near] with v hv mem
    intro ins cell
    obtain ⟨ofr,odr,ol,oi⟩:=hv ins cell
    have tr:χ.symm (χ v)∈H.outside:=by rw [χ.left_inv mem];exact sub ins
    obtain ⟨first,second⟩:=kn_actual_the_genuine_Faraday_and_Hodge_pair_after_any_constant_charge_phase_is_the_explicit_real_two_by_two_rotation_in_the_specified_original_orientation_not_an_existential_dual H A.orientation θ p (χ v) (wχ cell) tr
    refine ⟨?_,?_,?_,?_⟩
    · funext i j
      change Real.cos θ*F (χ v) i j-Real.sin θ*B (χ v) i j=_
      rw [ofr,odr,first]
    · funext i j
      change Real.sin θ*F (χ v) i j+Real.cos θ*B (χ v) i j=_
      rw [ofr,odr,second]
    · funext i j
      change α*L (χ v) i j=_
      rw [ol,kret]
      rfl
    · funext i j
      change α*Li (χ v) i j=_
      rw [oi,iret]
      rfl
  · intro h hh u
    let Y:=OriginalCornerTransversePlane D.axis
    let J:=fun v:Y=>z+D.frame (D.timeActualLip v,D.spatialActualLip v)
    let n:=D.nativeCornerSheetNullAxis h 0
    let v:=fderiv ℝ J 0 u
    obtain ⟨fz,bz,kz,iz⟩:=zero h hh u
    have ef:chartB RF z n v=Real.cos θ*chartB F z n v-Real.sin θ*chartB B z n v:=by
      rw [chartB_eval RF z n v,chartB_eval F z n v,chartB_eval B z n v]
      simp only [RF,Fin.sum_univ_succ]
      ring
    have ed:chartB RD z n v=Real.sin θ*chartB F z n v+Real.cos θ*chartB B z n v:=by
      rw [chartB_eval RD z n v,chartB_eval F z n v,chartB_eval B z n v]
      simp only [RD,Fin.sum_univ_succ]
      ring
    have ek:chartB RL z n v=α*chartB L z n v:=by
      rw [chartB_eval RL z n v,chartB_eval L z n v]
      simp only [RL,Fin.sum_univ_succ]
      ring
    have ei:chartB RI z n v=α*chartB Li z n v:=by
      rw [chartB_eval RI z n v,chartB_eval Li z n v]
      simp only [RI,Fin.sum_univ_succ]
      ring
    change chartB RF z n v=0 ∧ chartB RD z n v=0 ∧ chartB RL z n v=0 ∧ chartB RI z n v=0
    simp only [ef,ed,ek,ei,show chartB F z n v=0 from fz,show chartB B z n v=0 from bz,show chartB L z n v=0 from kz,show chartB Li z n v=0 from iz,mul_zero,sub_zero,add_zero,and_self]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.kn_actual_the_original_bifurcating_label_carries_the_actual_ADM_retimed_corrected_Komar_pair_and_the_genuine_Hodge_duality_phased_Faraday_pair_in_one_smooth_side_room_with_both_true_null_angular_traces_zero
