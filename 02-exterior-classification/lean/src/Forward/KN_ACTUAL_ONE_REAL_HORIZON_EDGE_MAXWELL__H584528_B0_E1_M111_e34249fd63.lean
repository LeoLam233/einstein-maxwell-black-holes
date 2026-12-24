import TOD2_FORWARD_KN_ACTUAL_THE_SAME_ORIGINAL_LABEL_AND_ITS_PHYSICAL_SHEET_TAG_REGISTER_THE_COMPLEX_CHARGE_AND_ERNST_POTENTIALS_TOGETHER_WITH_THE_F_H946310CB09_M111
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
theorem ClassificationInput.kn_actual_one_original_edge_label_has_one_common_smooth_boundary_room_with_its_nondegenerate_true_Ernst_phased_charge_actual_marked_Hodge_and_Komar_forms_and_their_two_axis_mixed_zeros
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
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (U Φ:E→ℂ) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<(D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧
      (∀y∈W,1/4<(U y).re ∧ (1/2:ℝ)<1-(-(α^2*H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y))))) ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ Φ W ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>B y i j) W ∧
        ContDiffOn ℝ ∞ (fun y=>L y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>Li y i j) W) ∧
      (∀ᶠ q in 𝓝 p,q∈side → χ q∈W →
        U (χ q)=(1-knActualRawPhysicalMarkedErnst H A q)/2 ∧
        Φ (χ q)=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H A q ∧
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
  obtain ⟨D,side,W,F,B,L,Li,os,pc,sub,germ,tag,potential,ow,pw,wχ,sm,raw,T,sp,zero⟩:=H.kn_actual_one_original_separated_corner_label_in_its_very_same_physical_side_germ_and_sheet_wedge_pays_the_actual_Ernst_and_phase_potentials_as_well_as_all_four_native_mixed_rows A l hP hM (Complex.mk (Real.cos θ) (Real.sin θ))
  obtain ⟨V,U,Φ,ov,pv,_,pos,us,fs,pots⟩:=potential
  let RF:Cov2:=fun y i j=>Real.cos θ*F y i j-Real.sin θ*B y i j
  let RD:Cov2:=fun y i j=>Real.sin θ*F y i j+Real.cos θ*B y i j
  let RL:Cov2:=fun y i j=>α*L y i j
  let RI:Cov2:=fun y i j=>α*Li y i j
  have kret:KR=(fun x=>α • knActualPhysicalCorrectedRealTwo H A.orientation A.electric A.magnetic x):=
    funext (kn_actual_the_true_retiming_of_the_original_input_scales_the_written_uncontracted_corrected_real_Killing_form_on_the_whole_spacetime_with_no_exception_for_stationary_fixed_points H A α ap)
  have iret:KI=(fun x=>α • actualCorrectedTwistTwo H A.orientation A.electric A.magnetic x):=
    funext (kn_actual_the_retimed_original_Killing_field_and_its_actual_first_order_electric_and_magnetic_potentials_give_the_genuine_corrected_twist_two_form_one_power_of_the_same_clock H A α ap)
  refine ⟨D,side,W∩V,U,Φ,RF,RD,RL,RI,os,pc,sub,germ,tag,ow.inter ov,⟨pw,pv⟩,(inter_subset_left.trans wχ),fun y hy=>pos y hy.2,us.mono inter_subset_right,fs.mono inter_subset_right,?_,?_,T,sp,?_⟩
  · intro i j
    obtain ⟨u₀,v₀,r₀,t₀⟩:=sm i j
    have u:=u₀.mono (show W∩V⊆W from inter_subset_left)
    have v:=v₀.mono (show W∩V⊆W from inter_subset_left)
    have r:=r₀.mono (show W∩V⊆W from inter_subset_left)
    have t:=t₀.mono (show W∩V⊆W from inter_subset_left)
    exact ⟨(contDiffOn_const.mul u).sub (contDiffOn_const.mul v),(contDiffOn_const.mul u).add (contDiffOn_const.mul v),contDiffOn_const.mul r,contDiffOn_const.mul t⟩
  · have near:χ.source∈𝓝 p:=(show IsOpen χ.source from isOpen_extChartAt_source p).mem_nhds (show p∈χ.source from mem_extChartAt_source p)
    filter_upwards [raw,near,pots] with v hv mem pvs
    intro ins cell
    obtain ⟨ofr,odr,ol,oi⟩:=hv ins cell.1
    have tr:χ.symm (χ v)∈H.outside:=by rw [χ.left_inv mem];exact sub ins
    obtain ⟨first,second⟩:=kn_actual_the_genuine_Faraday_and_Hodge_pair_after_any_constant_charge_phase_is_the_explicit_real_two_by_two_rotation_in_the_specified_original_orientation_not_an_existential_dual H A.orientation θ p (χ v) (wχ cell.1) tr
    refine ⟨(pvs ins).1,(pvs ins).2,?_,?_,?_,?_⟩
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
#print axioms EMClassification.ClassificationInput.kn_actual_one_original_edge_label_has_one_common_smooth_boundary_room_with_its_nondegenerate_true_Ernst_phased_charge_actual_marked_Hodge_and_Komar_forms_and_their_two_axis_mixed_zeros
