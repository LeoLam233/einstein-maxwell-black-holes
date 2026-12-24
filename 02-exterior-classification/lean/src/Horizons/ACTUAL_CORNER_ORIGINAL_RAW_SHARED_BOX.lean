import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_JET_BOX
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Separate the actual geometric chart data from the choice of side
so opposite lips can use exactly one physical frame and height pair. -/
structure ClassificationInput.OriginalCornerRawSharedBox
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) where
  frame : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel
  R : ℝ
  R_pos : 0 < R
  d : ℝ
  d_pos : 0 < d
  P : SpaceModel → ℝ
  Q : SpaceModel → ℝ
  P0 : P 0 = 0
  Q0 : Q 0 = 0
  KP : NNReal
  KQ : NNReal
  hP : LipschitzWith KP P
  hQ : LipschitzWith KQ Q
  chart : MapsTo (fun w => extChartAt STModel p p+frame w)
    (Ioo (-d) d ×ˢ ball (0:SpaceModel) R) (extChartAt STModel p).target
  actual : ∀ w ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R,
    let x := (extChartAt STModel p).symm (extChartAt STModel p p+frame w)
    (x ∈ H.outside ↔ Q w.2 < w.1 ∧ w.1 < P w.2) ∧
      (x ∈ H.HplusClosed ↔ w.1 = P w.2) ∧ (x ∈ H.HminusClosed ↔ w.1 = Q w.2)
  heights : ∀ x ∈ ball (0:SpaceModel) R,
    (P x,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R ∧
    (Q x,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R ∧
    ((Q x+P x)/2,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R
  vertical : ∀ t u x, (t,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R →
    (u,x) ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) R → t < u →
    TimelikePiece H.g H.timeDirection
      ((extChartAt STModel p).symm (extChartAt STModel p p+frame (t,x)))
      ((extChartAt STModel p).symm (extChartAt STModel p p+frame (u,x)))
  J : OriginalCornerFirstJet → OriginalCornerHessSlot
  smoothJ : ContDiff ℝ ∞ J
  cost : NNReal
  physicalJet : ∀ w ∈ ball (0:SpaceModel) R, 0 < (P-Q) w →
    ContDiffAt ℝ ∞ P w ∧ ContDiffAt ℝ ∞ Q w ∧ ‖fderiv ℝ (fderiv ℝ P) w‖ ≤ cost ∧
    ‖fderiv ℝ (fderiv ℝ Q) w‖ ≤ cost ∧
    ∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), fderiv ℝ (fderiv ℝ b) w = J (w,b w,fderiv ℝ b w)
  gapCost : ∀ w ∈ ball (0:SpaceModel) R, 0 < (P-Q) w →
    ‖fderiv ℝ (fderiv ℝ (P-Q)) w‖ ≤ (cost:ℝ)*((P-Q) w+‖fderiv ℝ (P-Q) w‖)

theorem ClassificationInput.original_corner_raw_shared_physical_box
    (H : ClassificationInput (M:=M) (S:=S)) {p : M}
    (hp : p ∈ H.HplusClosed) (hq : p ∈ H.HminusClosed) :
    Nonempty (H.OriginalCornerRawSharedBox p) := by
  obtain ⟨F,R,hR,d,hd,K,L,C,P,Q,J,hJ,hP,hQ,hP₀,hQ₀,hChart,hRead,hHeights,hVert,hJet⟩ :=
    H.actual_original_closed_horizons_jet_law_with_original_vertical_visibility hp hq
  exact ⟨⟨F,R,hR,d,hd,P,Q,hP₀,hQ₀,K,L,hP,hQ,hChart,hRead,hHeights,hVert,J,hJ,C,
    (fun x hx h => ⟨(hJet x hx h).1,(hJet x hx h).2.1,(hJet x hx h).2.2.1,
      (hJet x hx h).2.2.2.1,(hJet x hx h).2.2.2.2.2⟩),
    (fun x hx h => (hJet x hx h).2.2.2.2.1)⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_corner_raw_shared_physical_box
