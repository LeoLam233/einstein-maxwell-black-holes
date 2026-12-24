import TOD4_GRAPH_FACE_ACTUAL_ORIGINAL_NORMAL_REPACK_R2
import TOD2_CORNER_ORIGINAL_BOOST_PRESERVES_ACTUAL_NORMAL_PULL

/-! Equality of original chart pullbacks for the diagonal stationary
return. The metric used by the Taylor extension is precisely this
two-slot geometric pullback, in its true eigen-coordinates. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators Manifold
noncomputable section

def actualFacePhysicalCornerMatrix (g : Cov2) (C : SpaceTimeModel→SpaceTimeModel) : Cov2 :=
  fun x i j=>writtenCornerPullback g C x (actualFaceAmbientAxis i) (actualFaceAmbientAxis j)

theorem actualFace_writtenCornerPullback_smul
    (g : Cov2) (C : SpaceTimeModel→SpaceTimeModel) (x u v : SpaceTimeModel) (a b : ℝ) :
    writtenCornerPullback g C x (a • u) (b • v)=a*b*writtenCornerPullback g C x u v := by
  unfold writtenCornerPullback
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤:ENat):WithTop ENat) M]
  [IsManifold CutModel ((⊤:ENat):WithTop ENat) S]

theorem actualFace_same_real_corner_matrix_boost_germ
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t a : ℝ)
    (C : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (receipt : ∀ᶠ y in 𝓝 x,
      C y∈(extChartAt STModel p).target ∧
      H.flow.eval t ((extChartAt STModel p).symm (C y))∈(extChartAt STModel p).source ∧
      DifferentiableAt ℝ C y ∧ DifferentiableAt ℝ C (actualFaceWritingBoost a y) ∧
      (fun z=>chartWrittenFlow H.flow p (t,C z))=ᶠ[𝓝 y](fun z=>C (actualFaceWritingBoost a z))) :
    ∀ i j,(fun y=>actualFacePhysicalCornerMatrix (coordTensor H.g p) C y i j)=ᶠ[𝓝 x]
      (fun y=>actualFaceBoostScalar a i*actualFaceBoostScalar a j*
        actualFacePhysicalCornerMatrix (coordTensor H.g p) C (actualFaceWritingBoost a y) i j) := by
  intro i j
  filter_upwards [receipt] with y hy
  obtain ⟨r₀,r₁,d₀,d₁,inv⟩ := hy
  have e := H.actual_written_original_corner_metric_boost p t C (actualFaceWritingBoost a)
    r₀ r₁ d₀ d₁ inv (actualFaceAmbientAxis i) (actualFaceAmbientAxis j)
  rw [actualFaceWritingBoost_axes,actualFaceWritingBoost_axes,
    actualFace_writtenCornerPullback_smul] at e
  exact e

theorem actualFace_real_corner_period_germ_from_repacked_normal_exp
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (t a : ℝ)
    (b : OriginalCornerLabelsChart→M) (Lp Lm : OriginalCornerLabelsChart→SpaceTimeModel)
    (x : SpaceTimeModel)
    (box : ∀ᶠ z in 𝓝 (actualFaceNormalRepack x),
      let u := originalCornerNormalPhase b Lp Lm z.2 z.1.1 z.1.2
      H.actualExpBase u∈(extChartAt STModel p).source ∧
        (∃ v,H.Flight 1 u v) ∧
        H.flow.eval t (b z.2)=b z.2 ∧
        H.framePush t (b z.2) (Lp z.2)=a • Lp z.2 ∧
        H.framePush t (b z.2) (Lm z.2)=a⁻¹ • Lm z.2) :
    let C := H.actualWrittenCornerNormalExp p b Lp Lm∘actualFaceNormalRepack
    (fun z=>chartWrittenFlow H.flow p (t,C z))=ᶠ[𝓝 x](fun z=>C (actualFaceWritingBoost a z)) := by
  have f := H.actual_original_period_is_diagonal_in_normal_germ p t a b Lp Lm
    (actualFaceNormalRepack x) box
  have m := (actualFaceNormalRepack.continuous.continuousAt (x:=x)).tendsto
  refine (m.eventually f).mono ?_
  intro z hz
  change chartWrittenFlow H.flow p (t,H.actualWrittenCornerNormalExp p b Lp Lm (actualFaceNormalRepack z))=
    H.actualWrittenCornerNormalExp p b Lp Lm (actualFaceNormalRepack (actualFaceWritingBoost a z))
  rw [actualFaceWritingBoost_reads_original_normal_diagonal]
  exact hz

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_same_real_corner_matrix_boost_germ
#print axioms EMClassification.Tod4.actualFace_real_corner_period_germ_from_repacked_normal_exp
