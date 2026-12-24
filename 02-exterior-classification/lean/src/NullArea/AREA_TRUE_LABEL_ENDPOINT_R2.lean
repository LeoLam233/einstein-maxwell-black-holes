import RAY_ACTUAL_OPEN_ENDPOINT_BOREL
import NULL_AREA_SPHERE_LABEL_CHART_R3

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
namespace ClassificationInput

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {time : ℝ}

/-- At any actually admitted affine parameter, including a finite
terminal parameter, the true endpoint has a C² written extension in
the independent affine time and the two genuine sphere coordinates. -/
theorem sphereRayEndpoint_label_germ (hs : H.GoodSphere R) (a : ActualEndUnitSphere)
    {b : ℝ × LabelPlane} (hb : b.2 ∈ (extChartAt LabelPlaneModel a).target)
    (had : H.admittedRay x₀ hR time ((extChartAt LabelPlaneModel a).symm b.2) b.1) :
    ∃ p : M, ∃ P : ℝ × LabelPlane → SpaceTimeModel, ContDiffAt ℝ (1+1) P b ∧
      ∀ᶠ c in 𝓝 b, P c ∈ (extChartAt STModel p).target ∧
        H.sphereRayEndpoint R time (c.1,(extChartAt LabelPlaneModel a).symm c.2) =
          (extChartAt STModel p).symm (P c) := by
  obtain ⟨E,hT,hA,k,f,hshot⟩ := had
  obtain ⟨p,F,hF,hg⟩ := hshot.endpoint_germ hs
  let J : ℝ × LabelPlane → ℝ × SpaceModel := fun c => (c.1,writtenSphereLabel a c.2)
  let j : ℝ × LabelPlane → ℝ × ActualEndUnitSphere :=
    fun c => (c.1,(extChartAt LabelPlaneModel a).symm c.2)
  have hJb : J b = (b.1,E.final.val) := by simp [J,writtenSphereLabel,hA]
  have hjb : j b = (b.1,E.final) := by simp [j,hA]
  have hJ : ContDiffAt ℝ (1+1) J b := contDiffAt_fst.prodMk
    ((writtenSphereLabel_smooth a hb).comp b contDiffAt_snd)
  have hj : ContinuousAt j b := continuousAt_fst.prodMk
    (((continuousOn_extChartAt_symm a).continuousAt
      ((isOpen_extChartAt_target a).mem_nhds hb)).comp (f:=Prod.snd) continuousAt_snd)
  refine ⟨p,Prod.fst ∘ F ∘ J,?_,?_⟩
  · rw [← hJb] at hF
    exact contDiffAt_fst.comp b (hF.comp b hJ)
  · rw [← hjb] at hg
    filter_upwards [hj.tendsto.eventually hg] with c hc
    simpa only [hT,comp_apply,j,J,writtenSphereLabel] using hc

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.sphereRayEndpoint_label_germ
