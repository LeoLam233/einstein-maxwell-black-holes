import TOD4_MAXIMAL_GRAPH_SYMBOL_R8
import GEODESIC_ACTUAL_NORMAL_ENERGY

/-! Read the exact stationary graph lapse and directional conormal flux
in the same actual Lorentz metric.  α,η are the metric-dual vectors of
dτ-du and the varied slope; no timelike assumption on T is introduced. -/
namespace EMClassification.Tod4
open scoped Manifold
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def graphNormalOfCovector (g : MetricField M) (x : M) (α : TVec x) : TVec x :=
  (-(Real.sqrt (-g x α α))⁻¹) • α

theorem graphNormalOfCovector_lapse (g : MetricField M) (x : M) (α T : TVec x)
    (hα : g x α T = 1) (hP : 0 < -g x α α) :
    -g x (graphNormalOfCovector g x α) T =
        (Real.sqrt (-g x α α))⁻¹ ∧
    0 < -g x (graphNormalOfCovector g x α) T := by
  have h : -g x (graphNormalOfCovector g x α) T =
      (Real.sqrt (-g x α α))⁻¹ := by
    simp [graphNormalOfCovector, map_smul, smul_apply, hα]
  refine ⟨h, ?_⟩
  rw [h]
  exact inv_pos.mpr (Real.sqrt_pos.2 hP)

def trueGraphFluxLine (g : MetricField M) (x : M) (m : ℝ) (α η : TVec x)
    (s : ℝ) : ℝ :=
  m * (-g x (α-s • η) η) /
    Real.sqrt (-g x (α-s • η) (α-s • η))

theorem trueGraphFluxLine_reads (g : MetricField M) (hg : LorentzSignature g)
    (x : M) (m : ℝ) (α η : TVec x) :
    trueGraphFluxLine g x m α η =
    graphFluxRay m (-g x α α) (-g x η α) (g x η η) := by
  funext s
  have hsym := actualMetric_symmetry g hg x α η
  have hn : -g x (α-s • η) η = -g x η α + s * g x η η := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    rw [hsym]
    ring
  have hP : -g x (α-s • η) (α-s • η) =
      -g x α α - (2*(-g x η α))*s - (g x η η)*s^2 := by
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    rw [hsym]
    ring
  simp only [trueGraphFluxLine, graphFluxRay, hn, hP]

theorem trueGraphFluxLine_strictSymbol
    (g : MetricField M) (hg : LorentzSignature g)
    (x : M) (m : ℝ) (T α η : TVec x)
    (hm : 0 < m) (hP : 0 < -g x α α)
    (ht : g x α T = 1) (he : g x η T = 0) (hne : η ≠ 0) :
    let P := -g x α α
    let d := m / Real.sqrt P * (g x η η + (g x η α)^2 / P)
    HasDerivAt (trueGraphFluxLine g x m α η) d 0 ∧ 0 < d := by
  have hd := graphFluxRay_hasDerivAt m (-g x α α) (-g x η α) (g x η η) hP
  rw [← trueGraphFluxLine_reads g hg x m α η] at hd
  have hp : g x α α = -(-g x α α) := (neg_neg _).symm
  exact ⟨by simpa only [neg_sq] using hd,
    actualMaximalGraph_symbolPositive g hg x T α η hP hm hp ht he hne⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphNormalOfCovector_lapse
#print axioms EMClassification.Tod4.trueGraphFluxLine_reads
#print axioms EMClassification.Tod4.trueGraphFluxLine_strictSymbol
