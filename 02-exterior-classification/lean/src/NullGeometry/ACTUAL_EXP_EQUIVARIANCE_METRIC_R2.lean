import TOD6_ACTUAL_EXP_EQUIVARIANCE_GERM
import TOD6_HORIZON_PULLBACK_TRUE_EQUIVARIANCE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Equality of the two actual induced metrics for each returning
exponential germ. The proof differentiates the actual stationary
identity and consumes original physical isometry locally. -/
theorem actual_exp_equivariance_induced_metric (p : M) (t : ℝ)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hO : O ⊆ (extChartAt STModel p).target)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (u v : E → GeodesicState)
    (hu : DifferentiableAt ℝ u x)
    (hPair : ∀ᶠ y in 𝓝 x, u y ∈ A.domain ∧ v y ∈ A.domain ∧
      phaseOut p (v y) = H.stationaryPhase t (phaseOut p (u y))) :
    let G := coordTensor H.g p
    ∀ a b, immersionMetric G (A.exp ∘ v) x a b = immersionMetric G (A.exp ∘ u) x a b := by
  dsimp only
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let V := A.exp ∘ u
  let W := A.exp ∘ v
  let F := H.stationWrite t p p
  have hs := hPair.self_of_nhds
  have hξ : A.exp (u x) ∈ O := by
    rw [← A.unitArc_one hs.1]
    exact (A.unitArc_true hs.1 1 ⟨by norm_num,le_rfl⟩).1
  have hη : A.exp (v x) ∈ O := by
    rw [← A.unitArc_one hs.2.1]
    exact (A.unitArc_true hs.2.1 1 ⟨by norm_num,le_rfl⟩).1
  have hF := H.actualChartIVP_stationary_exp t p p A A hO hO hs.1 hs.2.1 hs.2.2
  have hSrc : H.flow.eval t (e.symm (V x)) ∈ e.source := hF.symm ▸ e.map_target (hO hη)
  have hV : DifferentiableAt ℝ V x :=
    ((A.joint_regular hs.1).snd.differentiableAt (by decide)).comp x hu
  have hIso := H.stationWrite_isometry t p p (hO hξ) hSrc
  have hGerm : W =ᶠ[𝓝 x] F ∘ V := H.actual_exp_written_equivariance_germ p t A hO u v hPair
  have hDiff : DifferentiableAt ℝ F (V x) := hIso.smooth.differentiableAt (by decide)
  have hIso' (a b : SpaceTimeModel) :
      chartB G (F (V x)) (fderiv ℝ F (V x) a) (fderiv ℝ F (V x) b) = chartB G (V x) a b :=
    hIso.germ.self_of_nhds a b
  intro a b
  exact horizon_pullback_from_exact_equivariance (chartB G) (chartB G) W V F (.id ℝ E) x
    hGerm hV hDiff hIso' a b

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_exp_equivariance_induced_metric

