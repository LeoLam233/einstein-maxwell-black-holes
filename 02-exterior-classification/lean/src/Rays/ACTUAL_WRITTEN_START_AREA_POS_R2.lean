import RAY_ACTUAL_WRITTEN_START_GRAM_R4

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

theorem writtenStartBeam_gram_pos (hs : H.GoodSphere R) {p : M}
    (hp : H.coverPoint x₀ E.finish ∈ (extChartAt STModel p).source) :
    ∃ v w : SpaceModel, inner ℝ E.final.val v = 0 ∧ inner ℝ E.final.val w = 0 ∧
      0 < beamGram H p (E.writtenStartBeam p) E.final.val v w 0 := by
  let a := E.final
  let x := H.tailSweep (E.time,R • a.val)
  let J := H.tailSpatial E.time (R • a.val)
  let k := H.sphereVel E.time R a
  let B := H.g x
  have hn (u : SpaceModel) (hu : inner ℝ a.val u = 0) : B k (J u) = 0 :=
    hs.state_normal a E.time (by rw [real_inner_smul_left,hu,mul_zero])
  obtain ⟨u,v,_,_,hu,hv,hsc⟩ := (hs.translated_frame a E.time x rfl).screen a k hn
  have hRpos := H.actualSphereRadius_pos hR
  let u' := R⁻¹ • u
  let v' := R⁻¹ • v
  refine ⟨u',v',?_,?_,?_⟩
  · change inner ℝ a.val (R⁻¹ • u) = 0
    rw [real_inner_smul_right,hu,mul_zero]
  · change inner ℝ a.val (R⁻¹ • v) = 0
    rw [real_inner_smul_right,hv,mul_zero]
  · rw [E.writtenStartBeam_gram_read hs hp]
    dsimp only [u',v']
    rw [smul_inv_smul₀ hRpos.ne',smul_inv_smul₀ hRpos.ne',E.finish_read]
    change 0 < rayGramDet (B (J u) (J u)) (B (J u) (J v)) (B (J v) (J v))
    have hu' : B (J u) (J u) = 1 := hsc.XX
    have huv' : B (J u) (J v) = 0 := hsc.XY
    have hv' : B (J v) (J v) = 1 := hsc.YY
    rw [hu',huv',hv']
    norm_num [rayGramDet]

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.writtenStartBeam_gram_pos
