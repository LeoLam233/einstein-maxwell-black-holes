import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_RAW_SHARED_BOX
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

omit [MeasurableSpace M] [BorelSpace M] in theorem lift_same_original_side_to_joint_smooth_jet_box
    (B : H.OriginalCornerRawSharedBox p)
    (e : SpaceModel) (he : ‖e‖ = 1) (v top : ℝ) (hv : 0 < v) (hTop : 0 < top)
    (K : NNReal) (κ : ℝ) (hκ : 0 < κ) (a : SpaceModel → ℝ) (ha : a 0 = 0)
    (hA : ∀ y ∈ closedBall (0:SpaceModel) v, ∀ z ∈ closedBall (0:SpaceModel) v,
      |a y-a z| ≤ (K:ℝ)*‖y-z‖)
    (hLip : ∀ y ∈ closedBall (0:SpaceModel) v,
      a y ∈ Ioo (-top) top ∧ (B.P-B.Q) (a y • e+y) = 0 ∧
      ∀ t ∈ Ioo (-top) top,
        (0 < (B.P-B.Q) (t • e+y) ∧ 0 < fderiv ℝ (B.P-B.Q) (t • e+y) e) ↔ a y < t)
    (hMargin : ∀ y ∈ closedBall (0:SpaceModel) v, ∀ t ∈ Ioo (-top) top, a y < t →
      t • e+y ∈ ball (0:SpaceModel) B.R ∧ κ ≤ fderiv ℝ (B.P-B.Q) (t • e+y) e) :
    ∃ D : H.OriginalOneSideCornerJetBox p, D.frame = B.frame ∧ D.bPlus = B.P ∧ D.bMinus = B.Q ∧
      D.axis = e ∧ D.lip = a ∧ D.v = v ∧ D.top = top := by
  have hDom (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v) (t : ℝ)
      (ht : t ∈ Ioo (-top) top) (hAt : a y < t) :
      t • e+y ∈ ball (0:SpaceModel) B.R ∧ 0 < (B.P-B.Q) (t • e+y) :=
    ⟨(hMargin y hy t ht hAt).1,(((hLip y hy).2.2 t ht).mpr hAt).1⟩
  have hJp (w : SpaceModel) (hw : w ∈ ball (0:SpaceModel) B.R) (hg : 0 < (B.P-B.Q) w)
      (b : SpaceModel → ℝ) (hb : b ∈ ({B.P,B.Q}:Set (SpaceModel → ℝ))) :
      ContDiffAt ℝ (1+1) b w ∧ ‖fderiv ℝ (fderiv ℝ b) w‖ ≤ B.cost ∧
        fderiv ℝ (fderiv ℝ b) w = B.J (w,b w,fderiv ℝ b w) := by
    obtain ⟨hp',hq',hpC,hqC,hLaw⟩ := B.physicalJet w hw hg
    rcases (show b=B.P ∨ b=B.Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb) with h|h
    · rw [h]; exact ⟨hp'.of_le (by simp),hpC,hLaw B.P (by simp)⟩
    · rw [h]; exact ⟨hq'.of_le (by simp),hqC,hLaw B.Q (by simp)⟩
  obtain ⟨O,hO,hO0,jp,jq,hJP,hJQ,hJRead⟩ :=
    horizon_corner_two_actual_height_jets_smooth_same_open_side e a v top B.R K hv hTop K.property ha
      hA B.P B.Q B.KP B.KQ B.cost B.hP B.hQ B.P0 B.Q0 (fun y hy => (hLip y hy).1)
      hDom B.J B.smoothJ hJp
  exact ⟨⟨B.frame,B.R,B.R_pos,B.d,B.d_pos,B.P,B.Q,B.P0,B.Q0,B.KP,B.KQ,B.hP,B.hQ,
    B.chart,B.actual,B.heights,B.vertical,e,he,v,hv,top,hTop,K,κ,hκ,a,ha,hA,hLip,hMargin,
    B.J,B.smoothJ,B.cost,B.physicalJet,O,hO,hO0,jp,jq,hJP,hJQ,hJRead⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ClassificationInput.OriginalCornerRawSharedBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalCornerRawSharedBox.lift_same_original_side_to_joint_smooth_jet_box
