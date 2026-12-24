import TOD4_GRAPH_APPENDIX_ACTUAL_L2_TEST_PAIRING_LIMIT_R3
import integration_tod3.SpinActualDifferenceWeakL2

/-! Passage from genuine approximate fluxes and their actual
directional derivatives in L² to the tested derivative on the
original chart. This is the local weak chain rule's limit, with
both compact test integrals on the very same restriction. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_same_single_direction_weak_limit
    (Ω : Opens SpaceModel) (e : SpaceModel)
    (f d : ℕ→SpaceModel→ℝ) (F D : SpaceModel→ℝ)
    (fi : ∀ n,MemLp (f n) 2 ((volume : Measure SpaceModel).restrict Ω))
    (di : ∀ n,MemLp (d n) 2 ((volume : Measure SpaceModel).restrict Ω))
    (FI : MemLp F 2 ((volume : Measure SpaceModel).restrict Ω))
    (DI : MemLp D 2 ((volume : Measure SpaceModel).restrict Ω))
    (fl : Tendsto (fun n=>∫ x in (Ω : Set SpaceModel),(f n x-F x)^2) atTop (𝓝 0))
    (dl : Tendsto (fun n=>∫ x in (Ω : Set SpaceModel),(d n x-D x)^2) atTop (𝓝 0))
    (h : ∀ n,TestedWeakDerivative volume Ω e (f n) (d n)) :
    TestedWeakDerivative volume Ω e F D := by
  intro φ hφ
  let μ := (volume : Measure SpaceModel).restrict Ω
  let δφ := chartDirectional e φ
  have P (ζ : SpaceModel→ℝ) (p : SmoothLocalTest Ω ζ) : MemLp ζ 2 μ := by
    have I : Integrable (fun x=>‖ζ x‖^2) (volume : Measure SpaceModel) :=
      ((p.1.continuous.norm).pow 2).integrable_of_hasCompactSupport (by
        simp only [pow_two]
        exact p.2.1.norm.mul_right)
    exact (memLp_two_iff_integrable_sq_norm p.1.continuous.aestronglyMeasurable).2 I.restrict
  have L := actualGraph_strongL2_pairing_limit d D φ di DI (P φ hφ) dl
  have R := actualGraph_strongL2_pairing_limit f F δφ fi FI (P δφ (hφ.directional e)) fl
  have ZZ (n : ℕ) : (∫ x,φ x*d n x ∂μ)=-(∫ x,δφ x*f n x ∂μ) := by
    rw [tested_integral_restrict_to_chart hφ (d n),
      tested_integral_restrict_to_chart (hφ.directional e) (f n)]
    exact h n φ hφ
  have E := tendsto_nhds_unique L (R.neg.congr (fun n=>(ZZ n).symm))
  rw [tested_integral_restrict_to_chart hφ D,
    tested_integral_restrict_to_chart (hφ.directional e) F] at E
  exact E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_single_direction_weak_limit
