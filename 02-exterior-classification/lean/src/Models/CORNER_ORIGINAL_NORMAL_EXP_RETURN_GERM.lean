import TOD2_CORNER_ORIGINAL_BOOST_PRESERVES_ACTUAL_NORMAL_PULL

/-! An original return at fixed labels yields the *same physical*
written diagonal map on a neighborhood, after the genuine stationary
Exp transport. Domain of flights and actual physical chart remain
visible. No reflection used in this result. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
abbrev OriginalCornerLabelsChart := ℝ×ℝ
abbrev OriginalCornerNormalCoordinates := (ℝ×ℝ)×OriginalCornerLabelsChart

def originalCornerDiagonal (a:ℝ) :
    OriginalCornerNormalCoordinates→L[ℝ]OriginalCornerNormalCoordinates :=
  let N := ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (a⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
  (N.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) OriginalCornerLabelsChart)).prod
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ) OriginalCornerLabelsChart)

theorem original_corner_diagonal_coords (a:ℝ) (z:OriginalCornerNormalCoordinates) :
    originalCornerDiagonal a z=((a*z.1.1,a⁻¹*z.1.2),z.2) := rfl

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.actualWrittenCornerNormalExp
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (b:OriginalCornerLabelsChart→M) (Lp Lm:OriginalCornerLabelsChart→SpaceTimeModel)
    (z:OriginalCornerNormalCoordinates) : SpaceTimeModel :=
  extChartAt STModel p (H.actualExpBase (originalCornerNormalPhase b Lp Lm z.2 z.1.1 z.1.2))

theorem ClassificationInput.actual_original_period_is_diagonal_in_normal_germ
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (t a:ℝ)
    (b:OriginalCornerLabelsChart→M) (Lp Lm:OriginalCornerLabelsChart→SpaceTimeModel)
    (x:OriginalCornerNormalCoordinates)
    (box:∀ᶠ z in 𝓝 x,
      let u := originalCornerNormalPhase b Lp Lm z.2 z.1.1 z.1.2
      H.actualExpBase u∈(extChartAt STModel p).source ∧
        (∃ v,H.Flight 1 u v) ∧
        H.flow.eval t (b z.2)=b z.2 ∧
        H.framePush t (b z.2) (Lp z.2)=a • Lp z.2 ∧
        H.framePush t (b z.2) (Lm z.2)=a⁻¹ • Lm z.2) :
    (fun z=>chartWrittenFlow H.flow p (t,H.actualWrittenCornerNormalExp p b Lp Lm z))
      =ᶠ[𝓝 x] (fun z=>H.actualWrittenCornerNormalExp p b Lp Lm (originalCornerDiagonal a z)) := by
  filter_upwards [box] with z hz
  dsimp only at hz
  obtain ⟨source,flight,base,plus,minus⟩ := hz
  have h := H.actual_stationary_acts_on_same_corner_normal_exp t b Lp Lm z.2 z.2
    z.1.1 z.1.2 a base plus minus flight
  unfold chartWrittenFlow ClassificationInput.actualWrittenCornerNormalExp
  dsimp only
  rw [(extChartAt STModel p).left_inv source,original_corner_diagonal_coords]
  exact congrArg (extChartAt STModel p) h

end
end EMClassification
#print axioms EMClassification.original_corner_diagonal_coords
#print axioms EMClassification.ClassificationInput.actual_original_period_is_diagonal_in_normal_germ
