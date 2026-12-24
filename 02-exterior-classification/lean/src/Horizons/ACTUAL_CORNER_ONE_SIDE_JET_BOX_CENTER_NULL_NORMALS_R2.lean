import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_NULL_ON_SIDE
import TOD6_HORIZON_ACTUAL_CORNER_CONTINUE_ORDINARY_NULL_TO_LIP
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_OPEN_SIDE_CLOSURE_R3
import TOD6_HORIZON_ACTUAL_CORNER_SAME_NORMAL_MARGIN_AT_LIP_R2
import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_ACTUAL_AXIS_DERIVATIVE

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

def upperLipCovector (B : H.OriginalOneSideCornerJetBox p) : SpaceTimeModel →L[ℝ] ℝ :=
  originalCornerAmbientConormal B.frame (originalCornerVerticalSlopeRead (B.jp 0).2)

def lowerLipCovector (B : H.OriginalOneSideCornerJetBox p) : SpaceTimeModel →L[ℝ] ℝ :=
  originalCornerAmbientConormal B.frame (originalCornerVerticalSlopeRead (B.jq 0).2)

/-- Two distinct exact original physical null directions at the same
original corner, read from the fixed same-side limiting jets. -/
theorem same_box_center_actual_normal_data (B : H.OriginalOneSideCornerJetBox p) :
    let G := coordTensor H.g p
    let z := extChartAt STModel p p
    let T := B.frame (1,0)
    let e := B.frame (0,B.axis)
    let P := B.upperLipCovector
    let Q := B.lowerLipCovector
    P T = 1 ∧ Q T = 1 ∧ P e < Q e ∧
      chartB G z (chartGradient G P z) (chartGradient G P z) = 0 ∧
      chartB G z (chartGradient G Q z) (chartGradient G Q z) = 0 := by
  dsimp only
  let G := coordTensor H.g p
  let z := extChartAt STModel p p
  let A := originalCornerVerticalAffine B.axis
  let W := B.room ∩ originalWedgeEpigraph B.lip (ball (0:SpaceModel) B.v) B.top
  let T := B.frame (1,0)
  let e := B.frame (0,B.axis)
  let U := B.upperLipCovector
  let V := B.lowerLipCovector
  have h0L : ((0:SpaceModel),B.lip 0) = (0:OriginalCornerVerticalDomain) := by rw [B.lip0]; rfl
  have hW0 : (0:OriginalCornerVerticalDomain) ∈ closure W := by
    have hP : ((0:SpaceModel),B.lip 0) ∈ B.room := h0L.symm ▸ B.room0
    have h := horizon_corner_same_lip_in_closure_written_open_side B.lip (ball 0 B.v) B.room
      B.room_open 0 (mem_ball_self B.v_pos) hP B.top (by rw [B.lip0]; exact B.top_pos)
    rw [h0L] at h
    exact h
  have hC : W ⊆ B.room ∩ originalWedgeEpigraph B.lip (closedBall (0:SpaceModel) B.v) B.top := by
    rintro y ⟨hy,hyv,hyl,hyu⟩
    exact ⟨hy,ball_subset_closedBall hyv,hyl,hyu⟩
  have hPhys (y : OriginalCornerVerticalDomain) (hy : y ∈ W) :
      A y ∈ ball (0:SpaceModel) B.R ∧ 0 < (B.bPlus-B.bMinus) (A y) ∧
        B.κ ≤ fderiv ℝ (B.bPlus-B.bMinus) (A y) B.axis := by
    obtain ⟨_,hyB,ha,ht⟩ := hC hy
    have hyT : y.2 ∈ Ioo (-B.top) B.top := ⟨(B.sameSide y.1 hyB).1.1.trans ha,ht⟩
    have hA : A y = y.2 • B.axis+y.1 := original_corner_vertical_affine_reads_actual_point B.axis y.1 y.2
    rw [hA]
    exact ⟨(B.actualMargin y.1 hyB y.2 hyT ha).1,(((B.sameSide y.1 hyB).2.2 y.2 hyT).mpr ha).1,
      (B.actualMargin y.1 hyB y.2 hyT ha).2⟩
  have hpC := (B.jp_smooth 0 B.room0).contDiffAt (B.room_open.mem_nhds B.room0)
  have hqC := (B.jq_smooth 0 B.room0).contDiffAt (B.room_open.mem_nhds B.room0)
  have hz : z ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hdet : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
    (actualWritten_lorentz_det_negative H.g H.lorentz p hz).ne
  have hG : ∀ i j, ContDiffAt ℝ 1 (fun w => G w i j) z := by
    intro i j
    have hM := ((actualChartB_smooth H.g H.g_smooth p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).of_le (by simp : (1:WithTop ENat) ≤ ∞)
    have hC : ContDiffAt ℝ 1 (fun w => chartB G w (eAxis i) (eAxis j)) z :=
      (hM.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hE : (fun w => chartB G w (eAxis i) (eAxis j)) = fun w => G w i j := by
      funext w
      rw [chartB_eval]
      simp [eAxis]
    rwa [←hE]
  have hP0 : (B.jp 0).1 = 0 := by
    have hR := original_wedge_continued_jet_value_is_actual_at_lip W (0:OriginalCornerVerticalDomain)
      hW0 B.jp (B.bPlus ∘ A) hpC.continuousAt (B.bpLip.continuous.comp A.continuous).continuousAt
      (fun y hy => congrArg Prod.fst (B.exactJets y (hC hy)).1)
    change (B.jp 0).1 = B.bPlus (A 0) at hR
    rw [map_zero,B.hp0] at hR
    exact hR
  have hQ0 : (B.jq 0).1 = 0 := by
    have hR := original_wedge_continued_jet_value_is_actual_at_lip W (0:OriginalCornerVerticalDomain)
      hW0 B.jq (B.bMinus ∘ A) hqC.continuousAt (B.bqLip.continuous.comp A.continuous).continuousAt
      (fun y hy => congrArg Prod.fst (B.exactJets y (hC hy)).2)
    change (B.jq 0).1 = B.bMinus (A 0) at hR
    rw [map_zero,B.hq0] at hR
    exact hR
  have hpz : z+B.frame ((B.jp 0).1,A 0) = z := by rw [hP0,map_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have hqz : z+B.frame ((B.jq 0).1,A 0) = z := by rw [hQ0,map_zero,←Prod.zero_eq_mk,map_zero,add_zero]
  have hpT := original_corner_ambient_conormal_reads_physical_columns B.frame
    (originalCornerVerticalSlopeRead (B.jp 0).2) B.axis
  have hqT := original_corner_ambient_conormal_reads_physical_columns B.frame
    (originalCornerVerticalSlopeRead (B.jq 0).2) B.axis
  have hAxis (L : OriginalCornerVerticalDomain →L[ℝ] ℝ) (b : SpaceModel → ℝ)
      (y : OriginalCornerVerticalDomain) (hy : DifferentiableAt ℝ b (A y))
      (hL : L = fderiv ℝ (b ∘ A) y) :
      originalCornerVerticalSlopeRead L B.axis = L (0,1) := by
    rw [hL,original_corner_vertical_true_slope_recovery B.axis b y hy,
      original_corner_vertical_actual_axis_derivative B.axis b y hy]
  have hPAt (y : OriginalCornerVerticalDomain) (hy : y ∈ W) :=
    ((B.physicalJet (A y) (hPhys y hy).1 (hPhys y hy).2.1).1).differentiableAt (by simp)
  have hQAt (y : OriginalCornerVerticalDomain) (hy : y ∈ W) :=
    ((B.physicalJet (A y) (hPhys y hy).1 (hPhys y hy).2.1).2.1).differentiableAt (by simp)
  have hPtrue (y : OriginalCornerVerticalDomain) (hy : y ∈ W) :
      originalCornerVerticalSlopeRead (B.jp y).2 B.axis = (B.jp y).2 (0,1) :=
    hAxis _ B.bPlus y (hPAt y hy) (congrArg Prod.snd (B.exactJets y (hC hy)).1)
  have hQtrue (y : OriginalCornerVerticalDomain) (hy : y ∈ W) :
      originalCornerVerticalSlopeRead (B.jq y).2 B.axis = (B.jq y).2 (0,1) :=
    hAxis _ B.bMinus y (hQAt y hy) (congrArg Prod.snd (B.exactJets y (hC hy)).2)
  have hBound (y : OriginalCornerVerticalDomain) (hy : y ∈ W) :
      B.κ ≤ fderiv ℝ (B.bPlus ∘ A) y (0,1)-fderiv ℝ (B.bMinus ∘ A) y (0,1) := by
    rw [original_corner_vertical_actual_axis_derivative B.axis B.bPlus y (hPAt y hy),
      original_corner_vertical_actual_axis_derivative B.axis B.bMinus y (hQAt y hy),
      ←sub_apply,←((hPAt y hy).hasFDerivAt.sub (hQAt y hy).hasFDerivAt).fderiv]
    exact (hPhys y hy).2.2
  have hM := horizon_corner_same_written_normal_gap_margin_at_lip W (0:OriginalCornerVerticalDomain) hW0
    B.jp B.jq (B.bPlus∘A) (B.bMinus∘A) B.κ hpC.continuousAt hqC.continuousAt
      (fun y hy => (B.exactJets y (hC hy)).1) (fun y hy => (B.exactJets y (hC hy)).2) hBound
  have hS : Continuous originalCornerVerticalSlopeRead :=
    ((ContinuousLinearMap.compL ℝ SpaceModel OriginalCornerVerticalDomain ℝ).flip
      (ContinuousLinearMap.inl ℝ SpaceModel ℝ)).continuous
  have hSlopeZero (f : OriginalCornerVerticalDomain → OriginalCornerVerticalJet)
      (hf : ContinuousAt f 0)
      (hSame : ∀ y ∈ W, originalCornerVerticalSlopeRead (f y).2 B.axis = (f y).2 (0,1)) :
      originalCornerVerticalSlopeRead (f 0).2 B.axis = (f 0).2 (0,1) := by
    have hL : ContinuousAt (fun y => originalCornerVerticalSlopeRead (f y).2 B.axis) 0 :=
      (hS.continuousAt.comp hf.snd).clm_apply continuousAt_const
    have hR : ContinuousAt (fun p : OriginalCornerVerticalDomain × (OriginalCornerVerticalDomain →L[ℝ] ℝ) =>
        p.2 (0,1)) (0,(f 0).2) := continuousAt_snd.clm_apply continuousAt_const
    exact horizon_corner_exact_hessian_pass_to_selected_lip W (0:OriginalCornerVerticalDomain)
      hW0 _ (fun y => (f y).2) (fun y => y.2 (0,1)) hL hf.snd hR hSame
  have hPtrue₀ := hSlopeZero B.jp hpC.continuousAt hPtrue
  have hQtrue₀ := hSlopeZero B.jq hqC.continuousAt hQtrue
  refine ⟨hpT.1,hqT.1,?_,?_,?_⟩
  · change originalCornerAmbientConormal B.frame (originalCornerVerticalSlopeRead (B.jp 0).2) e <
      originalCornerAmbientConormal B.frame (originalCornerVerticalSlopeRead (B.jq 0).2) e
    rw [hpT.2,hqT.2,hPtrue₀,hQtrue₀]
    linarith only [hM,B.gap_pos]
  · have hn := horizon_corner_continue_actual_ordinary_null_to_lip G z B.frame B.axis B.bPlus W 0 hW0
        B.jp hpC.continuousAt (fun y hy => ⟨hPAt y hy,(B.exactJets y (hC hy)).1⟩)
        (fun y hy => (B.same_box_two_physical_heights_null_on_side y (hC hy).2).1)
        (fun y hy => isUnit_iff_ne_zero.mpr
          (actualWritten_lorentz_det_negative H.g H.lorentz p
            (B.chart (B.heights (A y) (hPhys y hy).1).1)).ne)
        (by rwa [hpz]) (by rwa [hpz])
    change chartB G (z+B.frame ((B.jp 0).1,A 0))
      (chartGradient G U (z+B.frame ((B.jp 0).1,A 0))) (chartGradient G U (z+B.frame ((B.jp 0).1,A 0))) = 0 at hn
    rwa [hpz] at hn
  · have hn := horizon_corner_continue_actual_ordinary_null_to_lip G z B.frame B.axis B.bMinus W 0 hW0
        B.jq hqC.continuousAt (fun y hy => ⟨hQAt y hy,(B.exactJets y (hC hy)).2⟩)
        (fun y hy => (B.same_box_two_physical_heights_null_on_side y (hC hy).2).2)
        (fun y hy => isUnit_iff_ne_zero.mpr
          (actualWritten_lorentz_det_negative H.g H.lorentz p
            (B.chart (B.heights (A y) (hPhys y hy).1).2.1)).ne)
        (by rwa [hqz]) (by rwa [hqz])
    change chartB G (z+B.frame ((B.jq 0).1,A 0))
      (chartGradient G V (z+B.frame ((B.jq 0).1,A 0))) (chartGradient G V (z+B.frame ((B.jq 0).1,A 0))) = 0 at hn
    rwa [hqz] at hn

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_center_actual_normal_data
