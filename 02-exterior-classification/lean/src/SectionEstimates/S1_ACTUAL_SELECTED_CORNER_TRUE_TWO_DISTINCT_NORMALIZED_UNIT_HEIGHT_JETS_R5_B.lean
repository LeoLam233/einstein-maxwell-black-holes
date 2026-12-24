import TOD4_TOD5_S1_ACTUAL_RETAINED_VERTICAL_AFFINE_FRAME_TRANSPORTS_SAME_GRAPH_R3
import TOD4_TOD5_S1_ACTUAL_NORMALIZED_NULL_CONORMAL_GIVES_NATIVE_UNIT_SLOPE_R4
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

set_option maxHeartbeats 2200000 in
/-- Both unit gradients come from the same two real closed null
faces of the supplied selected original branch. Their inequality
is not an extra transversality premise after renormalizing. -/
theorem actualS1_same_selected_corner_two_normalized_height_gradients_are_distinct_unit
    (D : H.OriginalOneSideCornerJetBox p)
    (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (k : ℝ) (k0 : 0<k)
    (keep : A.symm (D.frame (1,0))=(k,0))
    (normal : ∀ x y,chartB (coordTensor H.g p) (extChartAt STModel p p) (A x) (A y)=
      -x.1*y.1+inner ℝ x.2 y.2) :
    ∃ (J : SpaceModel ≃L[ℝ] SpaceModel) (e : SpaceModel→L[ℝ]ℝ) (u v : SpaceModel),
      ‖u‖=1 ∧ ‖v‖=1 ∧ u≠v ∧
      (∀ t x,A.symm (D.frame (t,x))=(k*t+e x,J x)) ∧
      HasFDerivAt (fun y=>k*D.upperSpatialContinuation (J.symm y)+e (J.symm y))
        (innerSL ℝ u) (0:SpaceModel) ∧
      HasFDerivAt (fun y=>k*D.lowerSpatialContinuation (J.symm y)+e (J.symm y))
        (innerSL ℝ v) (0:SpaceModel) := by
  let W := D.frame.trans A.symm
  obtain ⟨J,e,track,df⟩ := actualS1_retained_vertical_affine_frame_keeps_same_weak_graph_and_face_gap W k k0 keep
  let G := coordTensor H.g p
  let z := extChartAt STModel p p
  let B := chartB G z
  have zt : z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have det : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
    (actualWritten_lorentz_det_negative H.g H.lorentz p zt).ne
  obtain ⟨_,_,gap,pN,qN⟩ := D.same_box_center_actual_normal_data
  obtain ⟨⟨up,uJ⟩,⟨lo,lJ⟩⟩ := D.same_box_center_continuations_have_original_first_jet
  let s := fderiv ℝ D.upperSpatialContinuation (0:SpaceModel)
  let r := fderiv ℝ D.lowerSpatialContinuation (0:SpaceModel)
  let uD := (k • s+e).comp J.symm.toContinuousLinearMap
  let vD := (k • r+e).comp J.symm.toContinuousLinearMap
  have upJ : originalCornerAmbientConormal D.frame s=D.upperLipCovector := by
    unfold s
    rw [uJ]
    rfl
  have loJ : originalCornerAmbientConormal D.frame r=D.lowerLipCovector := by
    unfold r
    rw [lJ]
    rfl
  have main (l : SpaceModel→L[ℝ]ℝ)
      (nul : B (chartGradient G (originalCornerAmbientConormal D.frame l) z)
        (chartGradient G (originalCornerAmbientConormal D.frame l) z)=0) :
      ∃ u : SpaceModel,‖u‖=1 ∧ (k • l+e).comp J.symm.toContinuousLinearMap=innerSL ℝ u := by
    let P := originalCornerAmbientConormal D.frame l
    let K := chartGradient G P z
    let d := (k • l+e).comp J.symm.toContinuousLinearMap
    have pairP (x : SpaceTimeModel) : P x= -B (-K) x := by
      change P x= -chartB G z (-K) x
      rw [map_neg,neg_apply,neg_neg,chartB_symm H.g H.lorentz p z K x]
      change P x=chartB G z x (chartGradient G P z)
      rw [chartGradient_pair _ _ _ _ det,P.hasFDerivAt.fderiv]
    have Kn : B (-K) (-K)=0 := by
      simp only [map_neg,neg_apply,neg_neg]
      exact nul
    apply actualS1_lorentz_clock_normalized_true_null_conormal_has_unit_gradient SpaceTimeModel
      B A normal (-K) Kn k k0 d
    intro t x
    let q := D.frame.symm (A (t,x))
    have qe : D.frame q=A (t,x) := D.frame.apply_symm_apply _
    have Jq : W q=(t,x) := by change A.symm (D.frame q)=_;rw [qe,A.symm_apply_apply]
    have Lq : (k*q.1+e q.2,J q.2)=(t,x) := (track q.1 q.2).symm.trans Jq
    have Tq : k*q.1+e q.2=t := congrArg Prod.fst Lq
    have Xq : J q.2=x := congrArg Prod.snd Lq
    rw [←pairP,←qe,←Tq,←Xq]
    have pq : P (D.frame q)=q.1-l q.2 := by
      change originalCornerCommonBoxConormal l (D.frame.symm (D.frame q))=q.1-l q.2
      rw [D.frame.symm_apply_apply]
      rfl
    rw [pq]
    unfold d
    rw [ContinuousLinearMap.comp_apply]
    change k*(q.1-l q.2)=k*q.1+e q.2-(k • l+e) (J.symm (J q.2))
    rw [J.symm_apply_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  obtain ⟨u,u1,du⟩ := main s (upJ.symm ▸ pN)
  obtain ⟨v,v1,dv⟩ := main r (loJ.symm ▸ qN)
  have diff : u≠v := by
    intro same
    have Q : uD=vD := du.trans (congrArg (innerSL ℝ) same) |>.trans dv.symm
    have E : s=r := by
      apply ContinuousLinearMap.ext
      intro x
      have F := congrArg (fun z : SpaceModel→L[ℝ]ℝ=>z (J x)) Q
      change (k • s+e) (J.symm (J x))=(k • r+e) (J.symm (J x)) at F
      rw [J.symm_apply_apply,add_apply,add_apply,
        smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at F
      exact mul_left_cancel₀ k0.ne' (add_right_cancel F)
    have F : D.upperLipCovector=D.lowerLipCovector := upJ.symm.trans
      ((congrArg (originalCornerAmbientConormal D.frame) E).trans loJ)
    exact gap.ne (congrArg (fun y : SpaceTimeModel→L[ℝ]ℝ=>y (D.frame (0,D.axis))) F)
  refine ⟨J,e,u,v,u1,v1,diff,track,?_,?_⟩
  · rw [←du]
    exact (df D.upperSpatialContinuation (fun _=>0) (fun _=>0)).2.2 (up.differentiableAt (by simp))
  · rw [←dv]
    exact (df D.lowerSpatialContinuation (fun _=>0) (fun _=>0)).2.2 (lo.differentiableAt (by simp))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_selected_corner_two_normalized_height_gradients_are_distinct_unit

