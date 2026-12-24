import TOD6_HORIZON_ACTUAL_CORNER_TWO_HEIGHTS_SMOOTH_JETS_SAME_OPEN_SIDE
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_PHYSICAL_ONE_SIDE_LIP_VERTICAL_VISIBILITY

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- One common original physical side and the two continued jets.
All downstream corner, metric, and label outputs must use this
same witness; the continuations are tested only on the real side. -/
structure ClassificationInput.OriginalOneSideCornerJetBox
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) where
  frame : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel
  R : ℝ
  R_pos : 0 < R
  d : ℝ
  d_pos : 0 < d
  bPlus : SpaceModel → ℝ
  bMinus : SpaceModel → ℝ
  hp0 : bPlus 0 = 0
  hq0 : bMinus 0 = 0
  lp : NNReal
  lq : NNReal
  bpLip : LipschitzWith lp bPlus
  bqLip : LipschitzWith lq bMinus
  chart : MapsTo (fun w => extChartAt STModel p p+frame w)
    (Ioo (-d) d ×ˢ ball (0:SpaceModel) R) (extChartAt STModel p).target
  actual : ∀ w ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R,
    let x := (extChartAt STModel p).symm (extChartAt STModel p p+frame w)
    (x ∈ H.outside ↔ bMinus w.2 < w.1 ∧ w.1 < bPlus w.2) ∧
      (x ∈ H.HplusClosed ↔ w.1 = bPlus w.2) ∧ (x ∈ H.HminusClosed ↔ w.1 = bMinus w.2)
  heights : ∀ x ∈ ball (0:SpaceModel) R,
    (bPlus x,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R ∧
    (bMinus x,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R ∧
    ((bMinus x+bPlus x)/2,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R
  vertical : ∀ t u x, (t,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R →
    (u,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R → t < u →
    TimelikePiece H.g H.timeDirection
      ((extChartAt STModel p).symm (extChartAt STModel p p+frame (t,x)))
      ((extChartAt STModel p).symm (extChartAt STModel p p+frame (u,x)))
  axis : SpaceModel
  unit_axis : ‖axis‖ = 1
  v : ℝ
  v_pos : 0 < v
  top : ℝ
  top_pos : 0 < top
  K : NNReal
  κ : ℝ
  gap_pos : 0 < κ
  lip : SpaceModel → ℝ
  lip0 : lip 0 = 0
  lipBound : ∀ y ∈ closedBall (0:SpaceModel) v, ∀ z ∈ closedBall (0:SpaceModel) v,
    |lip y-lip z| ≤ (K:ℝ)*‖y-z‖
  sameSide : ∀ y ∈ closedBall (0:SpaceModel) v,
    lip y ∈ Ioo (-top) top ∧ (bPlus-bMinus) (lip y • axis+y) = 0 ∧
      ∀ t ∈ Ioo (-top) top,
        (0 < (bPlus-bMinus) (t • axis+y) ∧ 0 < fderiv ℝ (bPlus-bMinus) (t • axis+y) axis) ↔ lip y < t
  actualMargin : ∀ y ∈ closedBall (0:SpaceModel) v, ∀ t ∈ Ioo (-top) top, lip y < t →
      t • axis+y ∈ ball (0:SpaceModel) R ∧ κ ≤ fderiv ℝ (bPlus-bMinus) (t • axis+y) axis
  J : OriginalCornerFirstJet → OriginalCornerHessSlot
  rhs_smooth : ContDiff ℝ ∞ J
  hCost : NNReal
  physicalJet : ∀ w ∈ ball (0:SpaceModel) R, 0 < (bPlus-bMinus) w →
    ContDiffAt ℝ ∞ bPlus w ∧ ContDiffAt ℝ ∞ bMinus w ∧ ‖fderiv ℝ (fderiv ℝ bPlus) w‖ ≤ hCost ∧
    ‖fderiv ℝ (fderiv ℝ bMinus) w‖ ≤ hCost ∧
    ∀ b ∈ ({bPlus,bMinus}:Set (SpaceModel → ℝ)), fderiv ℝ (fderiv ℝ b) w = J (w,b w,fderiv ℝ b w)
  room : Set OriginalCornerVerticalDomain
  room_open : IsOpen room
  room0 : 0 ∈ room
  jp : OriginalCornerVerticalDomain → OriginalCornerVerticalJet
  jq : OriginalCornerVerticalDomain → OriginalCornerVerticalJet
  jp_smooth : ContDiffOn ℝ ∞ jp room
  jq_smooth : ContDiffOn ℝ ∞ jq room
  exactJets : ∀ w ∈ room ∩ originalWedgeEpigraph lip (closedBall (0:SpaceModel) v) top,
    jp w = normOriginalWedgeFirstJet (bPlus ∘ originalCornerVerticalAffine axis) w ∧
    jq w = normOriginalWedgeFirstJet (bMinus ∘ originalCornerVerticalAffine axis) w

theorem ClassificationInput.original_one_side_corner_jet_box_from_H
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ H.HplusClosed) (hq : p ∈ H.HminusClosed) (hc : p ∈ closure H.outside) :
    Nonempty (H.OriginalOneSideCornerJetBox p) := by
  obtain ⟨L,R,hR,d,hd,Kp,Kq,C,P,Q,J,hJ,hP,hQ,hP0,hQ0,hChart,hJet,hRead,hHeights,hVert,axis,hAxis,
    v,hv,top,hTop,Ca,κ,hκ,a,ha,hLip,hMargin,hA⟩ :=
      H.actual_original_corner_one_true_exterior_side_lip_with_vertical_visibility hp hq hc
  let K : NNReal := ⟨max Ca 0,le_max_right _ _⟩
  have hB (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v) (z : SpaceModel)
      (hz : z ∈ closedBall (0:SpaceModel) v) : |a y-a z| ≤ (K:ℝ)*‖y-z‖ :=
    (hA y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hDom (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v) (t : ℝ)
      (ht : t ∈ Ioo (-top) top) (hAt : a y < t) :
      t • axis+y ∈ ball (0:SpaceModel) R ∧ 0 < (P-Q) (t • axis+y) :=
    ⟨(hMargin y hy t ht hAt).1,(((hLip y hy).2.2 t ht).mpr hAt).1⟩
  have hJp (w : SpaceModel) (hw : w ∈ ball (0:SpaceModel) R) (hg : 0 < (P-Q) w)
      (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ))) :
      ContDiffAt ℝ (1+1) b w ∧ ‖fderiv ℝ (fderiv ℝ b) w‖ ≤ C ∧
        fderiv ℝ (fderiv ℝ b) w = J (w,b w,fderiv ℝ b w) := by
    obtain ⟨hp',hq',hpC,hqC,hLaw⟩ := hJet w hw hg
    rcases (show b=P ∨ b=Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb) with h|h
    · rw [h]; exact ⟨hp'.of_le (by simp),hpC,hLaw P (by simp)⟩
    · rw [h]; exact ⟨hq'.of_le (by simp),hqC,hLaw Q (by simp)⟩
  obtain ⟨O,hO,hO0,jp,jq,hJP,hJQ,hJRead⟩ :=
    horizon_corner_two_actual_height_jets_smooth_same_open_side axis a v top R K hv hTop K.property ha
      hB P Q Kp Kq C hP hQ hP0 hQ0 (fun y hy => (hLip y hy).1) hDom J hJ hJp
  exact ⟨⟨L,R,hR,d,hd,P,Q,hP0,hQ0,Kp,Kq,hP,hQ,hChart,hRead,hHeights,hVert,axis,hAxis,v,hv,top,hTop,K,κ,hκ,
    a,ha,hB,hLip,hMargin,J,hJ,C,hJet,O,hO,hO0,jp,jq,hJP,hJQ,hJRead⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_one_side_corner_jet_box_from_H
