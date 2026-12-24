import NULL_AREA_ANY_LABEL_GRAM_R2
import NULL_AREA_SPHERE_LABEL_CHART_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x₀ hR)

theorem writtenStartBeam_gram_pos_of_residual (hs : H.GoodSphere R) {p : M}
    (hp : H.coverPoint x₀ E.finish ∈ (extChartAt STModel p).source)
    {v w : SpaceModel} (hv : v ≠ 0) (hw : ∀ c : ℝ, w-c • v ≠ 0) :
    0 < beamGram H p (E.writtenStartBeam p) E.final.val v w 0 := by
  rw [E.writtenStartBeam_gram_read hs hp,E.finish_read]
  let a := E.final
  let x := H.tailSweep (E.time,R • a.val)
  let J := H.tailSpatial E.time (R • a.val)
  let B := H.g x
  let B' : SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ J).comp (B.comp J)
  have hB (u q : SpaceModel) : B' u q = B (J u) (J q) := rfl
  have hsym (u q : SpaceModel) : B' u q = B' q u := by
    rw [hB,hB]
    exact actualMetric_symmetry H.g H.lorentz x _ _
  have hpos (u : SpaceModel) (hu : u ≠ 0) : 0 < B' u u := by
    rw [hB]
    exact (mul_pos (by norm_num : (0:ℝ) < 1/2) (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le
      ((hs.translated_frame a E.time x rfl).lower u)
  have hn := (H.actualSphereRadius_pos hR).ne'
  have hV : R • v ≠ 0 := smul_ne_zero hn hv
  have hW (c : ℝ) : R • w-c • (R • v) ≠ 0 := by
    rw [smul_comm c R v,← smul_sub]
    exact smul_ne_zero hn (hw c)
  exact rayGramDet_positive_of_residual B' hsym hpos hV hW

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.writtenStartBeam_gram_pos_of_residual
