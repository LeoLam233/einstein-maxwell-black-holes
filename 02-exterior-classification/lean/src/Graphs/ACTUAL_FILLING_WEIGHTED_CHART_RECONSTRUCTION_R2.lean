import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_RECONSTRUCT_L2_R2
import TOD4_GRAPH_L2_VARIABLE_COEFFICIENT_R3

/-! The reconstructed contribution is β times the actual compact
written approximant. Pointwise multiplication is a bounded map
on the original physical L² with exactly that a.e. reading. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_physical_chart_bounded_weighted_L2_lift
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source)
    (β : B→ℝ) (Bμ : Measurable β) (M : ℝ) (M₀ : 0≤M) (Bd : ∀ x,|β x|≤M) :
    ∃ R : Lp ℝ 2 ((volume : Measure SpaceModel).restrict (A.chart p '' K))→L[ℝ] Lp ℝ 2 A.volume,
      ∀ u, (R u : B→ℝ)=ᵐ[A.volume] (fun x=>β x * K.indicator (fun z=>u (A.chart p z)) x) := by
  obtain ⟨S,SH⟩ := actualFilling_physical_compact_chart_has_bounded_L2_lift A p K Kc Kn Ks
  let μ := A.volume
  let P := fun x=>β x • ContinuousLinearMap.id ℝ ℝ
  have Pm : Measurable P := Bμ.smul measurable_const
  have PB : ∀ᵐ x ∂μ,‖P x‖≤M := Eventually.of_forall (fun x=>by
    apply ContinuousLinearMap.opNorm_le_bound _ M₀
    intro v
    change ‖β x*v‖≤M*‖v‖
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Bd x) (norm_nonneg _))
  let J := stationaryGraphL2Coefficient μ P Pm.aestronglyMeasurable M M₀ PB
  refine ⟨J.comp S,?_⟩
  intro u
  have R := stationaryGraphL2Coefficient_ae_read μ P Pm.aestronglyMeasurable M M₀ PB (S u)
  filter_upwards [R,SH u] with x hx hy
  change J (S u) x=β x*K.indicator (fun z=>u (A.chart p z)) x
  rw [hx]
  change β x*S u x=_
  rw [hy]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_chart_bounded_weighted_L2_lift