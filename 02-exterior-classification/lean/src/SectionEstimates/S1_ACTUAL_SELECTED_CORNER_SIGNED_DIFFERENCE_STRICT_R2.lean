import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_LABEL_SIGNED_KEEPS_FUTURE_COLUMN_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_METRIC_JOINT_NULL_POSITIVE_R2
import TOD2_REALIZATION_ACTUAL_SAME_FUTURE_CAUSAL_PAIRING_NONPOSITIVE

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The sum of the two correctly oriented null conormals of the
actual original selected lip is strictly positive on every original
future causal vector. Their individual scales are set by the same
retained future vertical, and no guessed normal pair is introduced. -/
theorem actualS1_same_selected_corner_sum_differential_strict
    (D : H.OriginalOneSideCornerJetBox p)
    (W : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) :
    let z := extChartAt STModel p p
    ∀ u, ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) z u →
      0<(D.upperLipCovector + D.lowerLipCovector) u := by
  intro z u U
  let G := coordTensor H.g p
  let B := chartB G z
  let time := D.frame (1,0)
  let axis := D.frame (0,D.axis)
  let o := writtenTime H.timeDirection p z
  let P := D.upperLipCovector
  let Q := D.lowerLipCovector
  have ps : p∈(extChartAt STModel p).source := mem_extChartAt_source p
  have zt : z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source ps
  obtain ⟨pt,qt,gap,pNull,qNull⟩ := D.same_box_center_actual_normal_data
  have sym (u v : SpaceTimeModel) : B u v=B v u := chartB_symm H.g H.lorentz p z u v
  have det : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
    (actualWritten_lorentz_det_negative H.g H.lorentz p zt).ne
  have oF : o=chartForward p p (H.timeDirection p) := by
    change chartForward p ((extChartAt STModel p).symm z)
      (H.timeDirection ((extChartAt STModel p).symm z))=_
    rw [(extChartAt STModel p).left_inv ps]
  have oo : B o o<0 := by
    change chartB G z o o<0
    rw [oF,chartB_read_at_source H.g p p ps,chartBackward_forward p p ps]
    exact H.timelike_direction p
  have tt : B time time<0 := by
    change chartB G z time time<0
    rw [chartB_read_at_source H.g p p ps]
    exact W.1
  have tFuture : B time o<0 := by
    change chartB G z time o<0
    rw [oF,chartB_read_at_source H.g p p ps,chartBackward_forward p p ps]
    exact W.2
  let L := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have hz' : (0:SpaceTimeModel)+L z∈(extChartAt STModel p).target := by
    simpa only [L,ContinuousLinearEquiv.refl_apply,zero_add] using zt
  obtain ⟨A,F⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p 0 z L hz'
  have read (a b : SpaceTimeModel) :
      B a b= -(A a 0*A b 0)+∑ j : Ix3,A a j.succ*A b j.succ := by
    have h := F a b
    rw [nullFluxBoxMetric_bilinear] at h
    simpa only [L,ContinuousLinearEquiv.refl_apply,zero_add] using h
  let k := -chartGradient G P z
  let l := -chartGradient G Q z
  obtain ⟨k0,k2,kC⟩ := horizon_corner_normalized_raised_conormal_is_future_null
    G z (fun _=>time) det sym P pt pNull
  obtain ⟨l0,l2,lC⟩ := horizon_corner_normalized_raised_conormal_is_future_null
    G z (fun _=>time) det sym Q qt qNull
  have same (w : SpaceTimeModel) (w0 : w≠0) (w2 : B w w≤0) : B w time<0↔B w o<0 := by
    have h := (ConverseGlue.actual_lorentz_same_future_observers_can_be_interpolated B A read o time oo tt tFuture
      1 zero_le_one le_rfl).2 w w0 w2
    simpa only [sub_self,zero_smul,one_smul,zero_add] using h
  have kp : B k o<0 := (same k k0 k2.le).mp kC.2
  have lp : B l o<0 := (same l l0 l2.le).mp lC.2
  have up : B u o<0 := U.2
  have u2 : B u u≤0 := U.1
  have kp' := ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive B A read o u k oo u2 up k2.le kp
  have lp' := ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive B A read o u l oo u2 up l2.le lp
  have eqP : B u (chartGradient G P z)=P u := by
    change chartB G z u (chartGradient G P z)=P u
    rw [chartGradient_pair _ _ _ _ det,P.hasFDerivAt.fderiv]
  have eqQ : B u (chartGradient G Q z)=Q u := by
    change chartB G z u (chartGradient G Q z)=Q u
    rw [chartGradient_pair _ _ _ _ det,Q.hasFDerivAt.fderiv]
  have p0 : 0≤P u := by
    change B u (-chartGradient G P z)≤0 at kp'
    rw [map_neg,eqP] at kp'
    exact neg_nonpos.mp kp'
  have q0 : 0≤Q u := by
    change B u (-chartGradient G Q z)≤0 at lp'
    rw [map_neg,eqQ] at lp'
    exact neg_nonpos.mp lp'
  have u0 : u≠0 := by
    intro h
    rw [h,map_zero,zero_apply] at up
    exact (lt_irrefl _ up)
  change 0<P u+Q u
  by_contra! h
  have pz : P u=0 := by linarith only [p0,q0,h]
  have qz : Q u=0 := by linarith only [p0,q0,h]
  exact u2.not_gt (horizon_corner_original_metric_joint_null_kernel_positive
    H.g H.lorentz p z zt time axis P Q pt qt gap pNull qNull u u0 pz qz)

end ClassificationInput.OriginalOneSideCornerJetBox

/-- The difference of the true two signed defining functions of
the SAME supplied original exterior label reads the strict sum
conormal. This works even at a physical point with two branches. -/
theorem ClassificationInput.actualS1_selected_corner_signed_difference_has_strict_original_conormal
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (P : l.point∈H.HplusClosed) (Q : l.point∈H.HminusClosed) :
    let p := l.point
    let z := extChartAt STModel p p
    ∃ side : Set M,∃ f g : SpaceTimeModel→ℝ,
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
      f z=0 ∧ g z=0 ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧
      (∀ᶠ x in 𝓝 p,x∈side↔0<f (extChartAt STModel p x) ∧ 0<g (extChartAt STModel p x)) ∧
      (∀ u,ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) z u→
        0<fderiv ℝ (fun x=>f x-g x) z u) := by
  intro p z
  obtain ⟨D,vertical,side,f,g,So,Sc,SD,L,f0,g0,fC,gC,df,dg,sign⟩ :=
    H.actual_selected_corner_label_signed_germ_keeps_its_future_column l P Q
  obtain ⟨⟨_,upper⟩,⟨_,lower⟩⟩ := D.same_box_center_continuations_have_original_first_jet
  have fD : fderiv ℝ f z=D.lowerLipCovector := by
    rw [df,lower]
    rfl
  have gD : fderiv ℝ g z= -D.upperLipCovector := by
    rw [dg,upper]
    rfl
  refine ⟨side,f,g,So,Sc,SD,L,f0,g0,fC,gC,sign,?_⟩
  intro u U
  change 0<fderiv ℝ (f-g) z u
  have diff : fderiv ℝ (f-g) z=fderiv ℝ f z-fderiv ℝ g z :=
    ((fC.differentiableAt (by simp)).hasFDerivAt.sub
    (gC.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [diff,fD,gD,sub_neg_eq_add,add_comm]
  exact D.actualS1_same_selected_corner_sum_differential_strict vertical u U

end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_selected_corner_sum_differential_strict
#print axioms EMClassification.ClassificationInput.actualS1_selected_corner_signed_difference_has_strict_original_conormal
