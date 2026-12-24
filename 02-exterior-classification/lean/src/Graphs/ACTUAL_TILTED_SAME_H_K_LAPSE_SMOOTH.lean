import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER
import integration_tod3.StationaryActualGenericChartMetric

/-! Ordinary regularity of the same pulled geometric fields.
The chosen future unit normal and graph are evaluated before
taking the spatial derivatives, just as in the Jacobi equation. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_ambient_induced_metric_and_shape_smooth
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (U : Set SpaceTimeModel) (O : Set SpaceModel)
    (Uo : IsOpen U) (Oo : IsOpen O) (J : MapsTo j O U)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun z=>G z i k) U)
    (det : ∀ z∈U,(G z).det≠0)
    (jC : ContDiffOn ℝ ∞ j O) (nC : ContDiffOn ℝ ∞ n O) :
    (∀ i k,ContDiffOn ℝ ∞ (fun x=>actualGraphImmersionNativeH G j x i k) O) ∧
    ∀ a b : SpaceModel,ContDiffOn ℝ ∞ (fun x=>actualGraphImmersionNativeKField G j n x a b) O := by
  have B : ContDiffOn ℝ ∞ (chartB G∘j) O := (actual_chartMetricCLM_smooth G U g).comp jC J
  have Γ : ContDiffOn ℝ ∞ (chartGamma G∘j) O := (actual_chartGammaCLM_smooth G U Uo g det).comp jC J
  have dJ : ContDiffOn ℝ ∞ (fderiv ℝ j) O := jC.fderiv_of_isOpen Oo (by simp)
  have d₂J : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ j)) O := dJ.fderiv_of_isOpen Oo (by simp)
  have D (a : SpaceModel) : ContDiffOn ℝ ∞ (fun x=>fderiv ℝ j x a) O :=
    dJ.clm_apply contDiffOn_const
  constructor
  · intro i k
    exact (B.clm_apply (D (endUnitAxis i))).clm_apply (D (endUnitAxis k))
  · intro a b
    have K : ContDiffOn ℝ ∞ (fun x=>immersionSecond G j x a b) O := by
      simp only [immersionSecond_apply]
      exact ((d₂J.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
        ((Γ.clm_apply (D a)).clm_apply (D b))
    change ContDiffOn ℝ ∞ (fun x=>-chartB G (j x) (n x) (immersionSecond G j x a b)) O
    exact ((B.clm_apply nC).clm_apply K).neg

theorem actualGraph_same_restricted_killing_lapse_smooth
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (U : Set SpaceTimeModel) (O : Set SpaceModel) (J : MapsTo j O U)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun z=>G z i k) U)
    (jC : ContDiffOn ℝ ∞ j O) (nC : ContDiffOn ℝ ∞ n O) (tC : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (fun x=>graphWrittenPair G j n (T∘j) x) O :=
  (((actual_chartMetricCLM_smooth G U g).comp jC J).clm_apply nC).clm_apply (tC.comp jC J)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_ambient_induced_metric_and_shape_smooth
#print axioms EMClassification.Tod4.actualGraph_same_restricted_killing_lapse_smooth
