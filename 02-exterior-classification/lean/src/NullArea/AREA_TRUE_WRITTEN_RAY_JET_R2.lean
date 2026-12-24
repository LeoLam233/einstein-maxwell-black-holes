import NULL_AREA_TRUE_LABEL_ENDPOINT_R2
import NULL_AREA_ACTUAL_RAY_SHEET_IMAGE_R2
import RAY_ACTUAL_BEAM_FOCUSING_R6

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.beam_label_null_pair (h : E.Shot E.start s k f) (hs : H.GoodSphere R) :
    ∃ p : M, ∃ F : ℝ × SpaceModel → GeodesicState,
      ContDiffAt ℝ (1+1) F (s,E.final.val) ∧
      F (s,E.final.val) = phaseIn p (H.coverPoint x₀ E.start,k) ∧
      (∀ᶠ b in 𝓝 (s,E.final.val), b.2 ∈ ActualEndUnitSphere →
        (F b).1 ∈ (extChartAt STModel p).target ∧
        H.Flight b.1 (phaseOut p (F b)) (H.sphereState E.time R b.2)) ∧
      let z := F (s,E.final.val)
      let B := chartB (coordTensor H.g p) z.1
      B z.2 z.2 = 0 ∧
      (∀ u : SpaceModel, inner ℝ E.final.val u = 0 →
        B z.2 (fderiv ℝ F (s,E.final.val) (0,u)).1 = 0) ∧
      HasDerivAt (fun t => (F (t,E.final.val)).1) (-z.2) s := by
  obtain ⟨p,F,hp,hF,hv,hnear,hmatch⟩ := h.beam_match hs
  refine ⟨p,F,hF,hv,hnear,?_⟩
  dsimp only
  let b := (s,E.final.val)
  let z := F b
  let L := beamPositionCLM p F b
  have hz : z.1 ∈ (extChartAt STModel p).target := by
    rw [show z = _ from hv]
    exact (extChartAt STModel p).map_source hp
  have hy : phaseOut p z = (H.coverPoint x₀ E.start,k) := by
    rw [show z = _ from hv,phaseOut_in _ hp]
  have hzv : z.2 = chartForward p (H.coverPoint x₀ E.start) k := congrArg Prod.snd hv
  have hPair (u v : SpaceTimeModel) :
      chartB (coordTensor H.g p) z.1
        (chartForward p (H.coverPoint x₀ E.start) u) (chartForward p (H.coverPoint x₀ E.start) v) =
          H.g (H.coverPoint x₀ E.start) u v := by
    have hh := H.beam_metric_read hz u v
    rw [hy] at hh
    exact hh
  change chartB (coordTensor H.g p) z.1 z.2 z.2 = 0 ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hzv,hPair]
    exact h.null_at Relation.ReflTransGen.refl
  · intro u hu
    have hPos : chartForward p (H.coverPoint x₀ E.start) (L u) =
        (fderiv ℝ F b (0,u)).1 := by
      have hh := beamPosition_written hz u
      rw [hy] at hh
      exact hh
    rw [hzv,← hPos,hPair]
    let j := LabelJet.of_tangent E u hu
    exact (h.beam_trace_identified hs (hF.differentiableAt (by decide)) hp hv hmatch j j).1
  · exact (beam_sphere_label_time_jet E.final 0 (by simp) h.pos hF hnear).1

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.beam_label_null_pair
