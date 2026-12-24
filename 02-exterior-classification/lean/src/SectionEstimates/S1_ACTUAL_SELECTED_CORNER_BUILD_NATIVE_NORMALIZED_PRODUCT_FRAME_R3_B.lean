import TOD4_TOD5_S1_ACTUAL_CORNER_LORENTZ_FRAME_PRESERVES_GIVEN_VERTICAL_R2
import TOD6_HORIZON_ACTUAL_CORNER_LORENTZ_SPLIT_PHYSICAL_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- Construct the true product Lorentz frame at this very corner
while retaining its actual selected future vertical. The only
time rescaling is a single strictly positive scalar. -/
theorem actualS1_selected_original_corner_has_normalized_product_frame_along_same_vertical
    (D : H.OriginalOneSideCornerJetBox p)
    (future : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) :
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    ∃ (A : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (k : ℝ),
      0<k ∧ A.symm (D.frame (1,0))=(k,0) ∧
      ChartTimelike G (writtenTime H.timeDirection p) z (A (1,0)) ∧
      ∀ x y,chartB G z (A x) (A y)= -x.1*y.1+inner ℝ x.2 y.2 := by
  intro G z
  let e := extChartAt STModel p
  let B := chartB G z
  let v := D.frame (1,0)
  have ps : p∈e.source := mem_extChartAt_source p
  have zt : z∈e.target := e.map_source ps
  have W : ChartTimelike G (writtenTime H.timeDirection p) z v := by
    change ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
      ((extChartAt STModel p) p) v
    unfold ChartTimelike
    rw [chartB_read_at_source H.g p p ps,chartB_read_time H.g H.timeDirection p p ps]
    exact future
  have Hv : B v v<0 := W.1
  let I := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  have zz : (0:SpaceTimeModel)+I z∈e.target := by simpa only [I,ContinuousLinearEquiv.refl_apply,zero_add] using zt
  obtain ⟨T0,Tread⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p 0 z I zz
  have read (x y : SpaceTimeModel) : B x y= -(T0 x 0*T0 y 0)+∑ j : Ix3,T0 x j.succ*T0 y j.succ := by
    have Q := Tread x y
    rw [nullFluxBoxMetric_bilinear] at Q
    simpa only [I,ContinuousLinearEquiv.refl_apply,zero_add] using Q
  obtain ⟨T,⟨pos,Ts⟩,Tr⟩ := ConverseGlue.actualS1_corner_lorentz_normal_form_keeps_given_written_vertical
    B T0 read v Hv
  let J := fluxBoxFrame 1 (by norm_num)
  let A := J.trans T.symm
  let k := T v 0
  have JK (x : ℝ × SpaceModel) : J x 0=x.1 := by
    change 1*x.1=x.1
    rw [one_mul]
  have JR (x : ℝ × SpaceModel) (i : Ix3) : J x i.succ=x.2 i := rfl
  have E : A.symm v=(k,0) := by
    change J.symm (T v)=(k,0)
    apply J.injective
    rw [J.apply_symm_apply]
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact (JK (k,0)).symm
    · rw [JR,Ts]
      rfl
  have V : v=k • A (1,0) := by
    have Q := congrArg A E
    rw [A.apply_symm_apply] at Q
    have e : (k,(0:SpaceModel))=k • (1,0) := by simp
    rwa [e,map_smul] at Q
  have w : A (1,0)=k⁻¹ • v := by
    rw [V,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  refine ⟨A,k,pos,E,?_,?_⟩
  · rw [w]
    have q : 0<k⁻¹ := inv_pos.mpr pos
    change B (k⁻¹ • v) (k⁻¹ • v)<0 ∧ B (k⁻¹ • v) (writtenTime H.timeDirection p z)<0
    simp only [map_smul,smul_apply,smul_eq_mul]
    exact ⟨mul_neg_of_pos_of_neg q (mul_neg_of_pos_of_neg q W.1),mul_neg_of_pos_of_neg q W.2⟩
  · intro x y
    change B (A x) (A y)=_
    rw [Tr]
    have tx : T (A x)=J x := T.apply_symm_apply _
    have ty : T (A y)=J y := T.apply_symm_apply _
    rw [tx,ty]
    exact horizon_corner_flux_frame_split_flat_pair x y

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_selected_original_corner_has_normalized_product_frame_along_same_vertical

