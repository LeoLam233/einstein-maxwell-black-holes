import NULL_AREA_BOX_WEIGHTED_DIVERGENCE_R4
import TOD6_AFFINE_METRIC_SMOOTH
import TOD6_AFFINE_WRITTEN_ISOMETRY
import NULL_AREA_AC_SMOOTH_FACTORS_R2
import NULL_AREA_ZERO_EXTEND_FIELD

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

/-- Original metric volume times each compact cutoff coordinate
component is globally smooth by actual-chart zero extension. -/
theorem nullArea_actual_weightedComponent_compact
    (g : MetricField M) (hg : SmoothTwoTensor g) (hLor : LorentzSignature g)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {V : SpaceTimeModel → SpaceTimeModel} {C : Set SpaceTimeModel} (hC : IsCompact C)
    (hSupp : support V ⊆ C)
    (hReg : ∀ x ∈ C, z₀+L x ∈ (extChartAt STModel p).target)
    (hV : ∀ x, z₀+L x ∈ (extChartAt STModel p).target → ContDiffAt ℝ 1 V x)
    (i : Ix4) :
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    let W := fun x => chartVolumeDensity G x * V x i
    ContDiff ℝ 1 W ∧ HasCompactSupport W := by
  let G := nullFluxBoxMetric (coordTensor g p) z₀ L
  let W := fun x => chartVolumeDensity G x * V x i
  let A := (fun x : SpaceTimeModel => z₀+L x) ⁻¹' (extChartAt STModel p).target
  have hSW : support W ⊆ C := by
    intro x hx
    by_contra hh
    have h0 : V x = 0 := by
      by_contra hn
      exact hh (hSupp hn)
    exact hx (by change chartVolumeDensity G x * V x i = 0; rw [h0,PiLp.zero_apply,mul_zero])
  have hloc (x : SpaceTimeModel) (hx : x ∈ A) : ContDiffAt ℝ 1 W x := by
    have hρ := nullArea_volumeFactor_contDiffAt G
      (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative g hLor p hx))
      (nullArea_actual_affineMetric_contDiffAt g hg p z₀ x L hx)
    have hv := hV x hx
    exact hρ.mul ((axisRead i).contDiff.contDiffAt.comp x hv)
  exact ⟨nullArea_contDiff_of_support_inside hC.isClosed hReg hSW hloc,
    hC.of_isClosed_subset isClosed_closure (closure_minimal hSW hC.isClosed)⟩

end
end EMClassification
#print axioms EMClassification.nullArea_actual_weightedComponent_compact
