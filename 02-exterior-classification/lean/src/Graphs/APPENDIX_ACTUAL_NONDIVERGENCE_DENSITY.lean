import TOD4_GRAPH_APPENDIX_ACTUAL_BOOTSTRAP_DIFF_WEAK
import TOD4_GRAPH_APPENDIX_ACTUAL_LOCAL_H2_DENSITY_R2

/-! Identification of the actual nondivergence right side
from the same true divergence-form weak equation. Once
the local H¹ chain reads all horizontal rows, this leaves
no pointwise scalar residual as an extra hypothesis. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_original_weak_flux_same_divergence_density
    (Ω : Opens SpaceModel) (F D : Ix3→SpaceModel→ℝ) (G : SpaceModel→ℝ)
    (hF : ∀ i,ContinuousOn (F i) Ω) (hG : ContinuousOn G Ω)
    (dI : ∀ i,IntegrableOn (D i) Ω volume) (gI : IntegrableOn G Ω volume)
    (chain : ∀ i,TestedWeakDerivative volume Ω (endUnitAxis i) (F i) (D i))
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i y) G φ x)=0) :
    ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Ω,(∑ i : Ix3,D i x)=G x := by
  let J := fun x=>∑ i : Ix3,D i x
  have IJ : IntegrableOn J Ω volume := integrable_finsetSum _ (fun i _=>dI i)
  apply actualGraph_local_test_density_identification Ω J G IJ gI
  intro φ hφ
  have P (i : Ix3) : Integrable (fun x=>φ x*D i x) volume :=
    hφ.integrable_mul (dI i).locallyIntegrableOn
  have K := weak φ hφ
  rw [actualGraph_weak_flux_sum_of_true_integrals Ω F G φ hφ hF hG] at K
  unfold J
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _=>P i)]
  simp_rw [fun i=>chain i φ hφ,Finset.sum_neg_distrib]
  linarith only [K]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_weak_flux_same_divergence_density
