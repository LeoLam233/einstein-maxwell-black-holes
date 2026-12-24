import TOD6_HORIZON_ACTUAL_CORNER_RAW_SHARED_BOX_LIFT_ONE_SIDE_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_EXACT_LIP_ROOM

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalCornerRawSharedBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

omit [MeasurableSpace M] [BorelSpace M] in theorem same_physical_axis_label_box_from_top_disks
    (B : H.OriginalCornerRawSharedBox p) (e : SpaceModel) (he : ‖e‖ = 1)
    (r κ ε η : ℝ) (hr : 0 < r) (hrR : r ≤ B.R) (hκ : 0 < κ) (hε : 0 < ε) (hη : 0 < η)
    (hSign : ∀ x ∈ ball (0:SpaceModel) r, 0 < (B.P-B.Q) x →
      fderiv ℝ (B.P-B.Q) x e ≤ -κ ∨ κ ≤ fderiv ℝ (B.P-B.Q) x e)
    (hTop : ∀ a ∈ Ioo 0 ε, ∀ y : SpaceModel, ‖y‖ ≤ η*a →
      0 < (B.P-B.Q) (a • e+y) ∧ κ ≤ fderiv ℝ (B.P-B.Q) (a • e+y) e) :
    ∃ D : H.OriginalOneSideCornerJetBox p, D.frame = B.frame ∧ D.bPlus = B.P ∧ D.bMinus = B.Q ∧ D.axis = e := by
  have h0 : (B.P-B.Q) 0 = 0 := by simp only [Pi.sub_apply,B.P0,B.Q0,sub_zero]
  have hS (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) r) (hp : 0 < (B.P-B.Q) x) :
      ContDiffAt ℝ (1+1) (B.P-B.Q) x ∧
        (fderiv ℝ (B.P-B.Q) x e ≤ -κ ∨ κ ≤ fderiv ℝ (B.P-B.Q) x e) := by
    obtain ⟨hp',hq',_,_,_⟩ := B.physicalJet x (ball_subset_ball hrR hx) hp
    exact ⟨(hp'.of_le (by simp)).sub (hq'.of_le (by simp)),hSign x hx hp⟩
  obtain ⟨v,hv,t,ht,a,ha,hLip,hRoom,hAL⟩ :=
    horizon_corner_original_one_side_exact_Lipschitz_lip_with_room (B.P-B.Q) (B.KP+B.KQ)
      (B.hP.sub B.hQ) h0 e he κ r ε η hκ hr hε hη hS hTop
  let K : NNReal := ⟨((B.KP+B.KQ:NNReal):ℝ)/κ,div_nonneg (by positivity) hκ.le⟩
  have hMargin (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v) (s : ℝ)
      (hs : s ∈ Ioo (-t) t) (ha' : a y < s) :
      s • e+y ∈ ball (0:SpaceModel) B.R ∧ κ ≤ fderiv ℝ (B.P-B.Q) (s • e+y) e := by
    have h := ((hLip y hy).2.2 s hs).mpr ha'
    exact ⟨ball_subset_ball hrR (hRoom y hy s hs),
      (hSign _ (hRoom y hy s hs) h.1).resolve_left (by linarith only [h.2,hκ])⟩
  obtain ⟨D,hf,hp,hq,he',_⟩ := B.lift_same_original_side_to_joint_smooth_jet_box
    e he v t hv ht K κ hκ a ha hAL hLip hMargin
  exact ⟨D,hf,hp,hq,he'⟩

omit [MeasurableSpace M] [BorelSpace M] in theorem same_physical_two_label_boxes_from_top_bottom_disks
    (B : H.OriginalCornerRawSharedBox p) (e : SpaceModel) (he : ‖e‖ = 1)
    (r κ ε₁ ε₂ η₁ η₂ : ℝ) (hr : 0 < r) (hrR : r ≤ B.R) (hκ : 0 < κ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hSign : ∀ x ∈ ball (0:SpaceModel) r, 0 < (B.P-B.Q) x →
      fderiv ℝ (B.P-B.Q) x e ≤ -κ ∨ κ ≤ fderiv ℝ (B.P-B.Q) x e)
    (hTop : ∀ a ∈ Ioo 0 ε₁, ∀ y : SpaceModel, ‖y‖ ≤ η₁*a →
      0 < (B.P-B.Q) (a • e+y) ∧ κ ≤ fderiv ℝ (B.P-B.Q) (a • e+y) e)
    (hBottom : ∀ a ∈ Ioo 0 ε₂, ∀ y : SpaceModel, ‖y‖ ≤ η₂*a →
      0 < (B.P-B.Q) ((-a) • e+y) ∧ fderiv ℝ (B.P-B.Q) ((-a) • e+y) e ≤ -κ) :
    ∃ U D : H.OriginalOneSideCornerJetBox p,
      U.frame = B.frame ∧ D.frame = B.frame ∧ U.bPlus = B.P ∧ D.bPlus = B.P ∧
      U.bMinus = B.Q ∧ D.bMinus = B.Q ∧ U.axis = e ∧ D.axis = -e := by
  have hSign₂ (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) r) (hp : 0 < (B.P-B.Q) x) :
      fderiv ℝ (B.P-B.Q) x (-e) ≤ -κ ∨ κ ≤ fderiv ℝ (B.P-B.Q) x (-e) := by
    rw [map_neg]
    rcases hSign x hx hp with h|h
    · exact Or.inr (by linarith only [h])
    · exact Or.inl (by linarith only [h])
  have hTop₂ (t : ℝ) (ht : t ∈ Ioo 0 ε₂) (y : SpaceModel) (hy : ‖y‖ ≤ η₂*t) :
      0 < (B.P-B.Q) (t • (-e)+y) ∧ κ ≤ fderiv ℝ (B.P-B.Q) (t • (-e)+y) (-e) := by
    rw [smul_neg,←neg_smul,map_neg]
    exact ⟨(hBottom t ht y hy).1,by linarith only [(hBottom t ht y hy).2]⟩
  obtain ⟨U,hUf,hUP,hUQ,hUe⟩ := B.same_physical_axis_label_box_from_top_disks e he r κ ε₁ η₁
    hr hrR hκ hε₁ hη₁ hSign hTop
  obtain ⟨D,hDf,hDP,hDQ,hDe⟩ := B.same_physical_axis_label_box_from_top_disks (-e) (by rwa [norm_neg])
    r κ ε₂ η₂ hr hrR hκ hε₂ hη₂ hSign₂ hTop₂
  exact ⟨U,D,hUf,hDf,hUP,hDP,hUQ,hDQ,hUe,hDe⟩

end ClassificationInput.OriginalCornerRawSharedBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalCornerRawSharedBox.same_physical_axis_label_box_from_top_disks
#print axioms EMClassification.ClassificationInput.OriginalCornerRawSharedBox.same_physical_two_label_boxes_from_top_bottom_disks
