import DOC_ACTUAL_CHART_CENTER_TENSOR_R3
import GEODESIC_ACTUAL_WRITTEN_CHART_ISOMORPHISM
import GEODESIC_ACTUAL_LORENTZ_NONDEGENERACY

open Set
open scoped Manifold BigOperators Matrix
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Off-center row readback for the *same* coordTensor in the field
equations. The fixed original eAxis basis and the actual chart inverse
derivative are both retained. -/
theorem actualWrittenMetric_row (g : MetricField M) (p : M)
    (z : SpaceTimeModel) (i : Ix4) (v : SpaceTimeModel) :
    let e := extChartAt STModel p
    let J := mfderiv STModel STModel e.symm z
    (coordTensor g p z *ᵥ fun j => v j) i = g (e.symm z) (J (eAxis i)) (J v) := by
  let e := extChartAt STModel p
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm z) := mfderiv STModel STModel e.symm z
  let L : SpaceTimeModel →L[ℝ] ℝ := (g (e.symm z) (J (eAxis i))).comp J
  change (coordTensor g p z *ᵥ fun j => v j) i = L v
  calc
    _ = ∑ j : Ix4, L (eAxis j) * v j := rfl
    _ = L (∑ j : Ix4, v j • eAxis j) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg L (sum_smul_eAxis v)

/-- A zero row vector in the written matrix must be the zero coordinate
vector at every true point of the chart target. -/
theorem actualWrittenMetric_kernel_zero
    [IsManifold STModel 1 M] (g : MetricField M) (hg : LorentzSignature g)
    (p : M) (z : SpaceTimeModel) (hz : z ∈ (extChartAt STModel p).target)
    (v : SpaceTimeModel) (hv : coordTensor g p z *ᵥ (fun j => v j) = 0) : v = 0 := by
  let e := extChartAt STModel p
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm z) := mfderiv STModel STModel e.symm z
  have hJ : Function.Bijective J := actualWrittenInverseDerivative_bijective p z hz
  let B : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ := g (e.symm z)
  let J0 : SpaceTimeModel →L[ℝ] SpaceTimeModel := J
  let L : SpaceTimeModel →L[ℝ] ℝ := (B.flip (J0 v)).comp J0
  have hrow (i : Ix4) : L (eAxis i) = 0 := by
    have h := actualWrittenMetric_row g p z i v
    change (coordTensor g p z *ᵥ fun j => v j) i = L (eAxis i) at h
    rw [hv] at h
    exact h.symm
  have hL (u : SpaceTimeModel) : L u = 0 := by
    rw [← sum_smul_eAxis u,map_sum]
    exact Finset.sum_eq_zero (fun i _ => by rw [map_smul,hrow i,smul_zero])
  have hker : J v = 0 := by
    apply actualLorentz_nondegenerate g hg (e.symm z) (J v)
    intro u
    obtain ⟨w,rfl⟩ := hJ.2 u
    exact hL w
  apply hJ.1
  rw [map_zero]
  exact hker

end EMClassification

#print axioms EMClassification.actualWrittenMetric_row
#print axioms EMClassification.actualWrittenMetric_kernel_zero
