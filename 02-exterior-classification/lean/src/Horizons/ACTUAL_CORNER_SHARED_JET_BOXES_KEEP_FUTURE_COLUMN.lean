import TOD6_HORIZON_ACTUAL_CORNER_RAW_SHARED_BOX_KEEPS_FUTURE_COLUMN
import TOD6_HORIZON_ACTUAL_CORNER_RAW_SHARED_BOX_TWO_SIDE_JETS_R2
import TOD6_HORIZON_ACTUAL_CORNER_SAME_SIGNED_AXIS_LOWER_ALTERNATIVE
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_AXIS_AND_TOP_FROM_HESSIAN
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_FRAME_GAP_CLOSURE_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.original_corner_shared_actual_jet_boxes_keep_same_future_column
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ H.HplusClosed) (hq : p ∈ H.HminusClosed) (hc : p ∈ closure H.outside) :
    ∃ B : H.OriginalCornerRawSharedBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (B.frame (1,0))) ∧ ∃ U : H.OriginalOneSideCornerJetBox p,
      U.frame = B.frame ∧ U.bPlus = B.P ∧ U.bMinus = B.Q ∧
      (∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x → fderiv ℝ (U.bPlus-U.bMinus) x U.axis ≠ 0) ∧
      ((∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ ball 0 B.R → 0 < (B.P-B.Q) x →
          0 < fderiv ℝ (B.P-B.Q) x U.axis) ∨
        ∃ D : H.OriginalOneSideCornerJetBox p,
          D.frame = B.frame ∧ D.bPlus = B.P ∧ D.bMinus = B.Q ∧ D.axis = -U.axis) := by
  obtain ⟨B,hFuture⟩ := H.original_corner_raw_shared_physical_box_keeps_future_column hp hq
  let U := Ioo (-B.d) B.d ×ˢ ball (0:SpaceModel) B.R
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hZ : (0:ℝ × SpaceModel) ∈ U := ⟨⟨neg_lt_zero.mpr B.d_pos,B.d_pos⟩,mem_ball_self B.R_pos⟩
  have hW := H.actual_corner_positive_gap_local_closure p hc B.frame U hU hZ B.chart B.P B.Q
    (fun y hy => (B.actual y hy).1) B.R B.R_pos
  have h0 : (B.P-B.Q) 0 = 0 := by simp only [Pi.sub_apply,B.P0,B.Q0,sub_zero]
  have hS (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) B.R) (hpos : 0 < (B.P-B.Q) x) :
      ContDiffAt ℝ (1+1) B.P x ∧ ContDiffAt ℝ (1+1) B.Q x :=
    ⟨(B.physicalJet x hx hpos).1.of_le (by simp),(B.physicalJet x hx hpos).2.1.of_le (by simp)⟩
  obtain ⟨e,he,κ,hκ,r,hr,hrR,hSigns,ε,hε,η,hη,hTop⟩ :=
    horizon_corner_same_gap_original_axis_and_top_disks B.P B.Q B.R (B.cost:ℝ) B.R_pos B.cost.property
      B.cost B.KP B.KQ B.hP B.hQ h0 hW hS B.gapCost
      (fun y hy hp' => ⟨(B.physicalJet y hy hp').2.2.1,(B.physicalJet y hy hp').2.2.2.1⟩)
  have hNZ : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (B.P-B.Q) x →
      fderiv ℝ (B.P-B.Q) x e ≠ 0 := by
    filter_upwards [ball_mem_nhds (0:SpaceModel) hr] with x hx hp'
    rcases hSigns x hx hp' with h|h <;> linarith only [h,hκ]
  rcases original_corner_same_signed_axis_no_lower_or_common_bottom B.P B.Q B.KP B.KQ B.hP B.hQ h0 e he
    r (B.cost:ℝ) κ hr B.cost.property hκ (fun x hx => hS x (ball_subset_ball hrR hx))
    (fun x hx => B.gapCost x (ball_subset_ball hrR hx)) hSigns with hOnly|⟨ε₂,hε₂,η₂,hη₂,hBottom⟩
  · obtain ⟨A,hf,hp',hq',he'⟩ :=
      B.same_physical_axis_label_box_from_top_disks e he r κ ε η hr hrR hκ hε hη hSigns hTop
    refine ⟨B,hFuture,A,hf,hp',hq',by rw [hp',hq',he']; exact hNZ,Or.inl ?_⟩
    filter_upwards [hOnly,ball_mem_nhds (0:SpaceModel) hr] with x hx hxr _ hxg
    rw [he']
    exact hκ.trans_le (hx hxr hxg)
  · obtain ⟨A,D,hAf,hDf,hAP,hDP,hAQ,hDQ,hAe,hDe⟩ :=
      B.same_physical_two_label_boxes_from_top_bottom_disks e he r κ ε ε₂ η η₂
        hr hrR hκ hε hε₂ hη hη₂ hSigns hTop hBottom
    exact ⟨B,hFuture,A,hAf,hAP,hAQ,by rw [hAP,hAQ,hAe]; exact hNZ,Or.inr ⟨D,hDf,hDP,hDQ,hDe.trans (congrArg Neg.neg hAe).symm⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_corner_shared_actual_jet_boxes_keep_same_future_column
