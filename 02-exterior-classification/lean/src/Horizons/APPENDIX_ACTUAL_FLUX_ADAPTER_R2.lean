import TOD6_HORIZON_FULL_HORIZONTAL_PHYSICAL_FLUX_R2
import TOD6_HORIZON_GRAPH_PAIR_EXTENDED_GAP_WEAK_R3
import DOC_ACTUAL_END_METRIC_READ_R3

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_appendix_axis_read (i j : Fin 3) :
    endUnitAxis j i = if i = j then 1 else 0 := by
  simp [endUnitAxis,eq_comm]

theorem horizon_appendix_axis_same (i : Fin 3) :
    endUnitAxis i = nullAreaWrittenAxis i := by
  rw [horizon_actual_nullAxis_eq_writtenBasis]
  exact endUnitAxis_basis i

def horizonAppendixActualFlux (G : Cov2) (J : SpaceModel × ℝ × SpaceModel) (i : Fin 3) : ℝ :=
  (∑ j : Fin 3,horizonPhysicalGraphA G J.1 i J.2.1 j * J.2.2 j) +
    horizonPhysicalGraphC G J.1 i J.2.1

def horizonAppendixActualJet (b : SpaceModel → ℝ) (x : SpaceModel) :
    SpaceModel × ℝ × SpaceModel :=
  (x,b x,∑ j : Fin 3,fderiv ℝ b x (endUnitAxis j) • endUnitAxis j)

theorem horizon_appendix_actual_jet_reads_slope (b : SpaceModel → ℝ)
    (x : SpaceModel) (j : Fin 3) :
    (horizonAppendixActualJet b x).2.2 j = fderiv ℝ b x (nullAreaWrittenAxis j) := by
  change (∑ k : Fin 3,fderiv ℝ b x (endUnitAxis k) • endUnitAxis k) j = _
  rw [← horizon_appendix_axis_same j]
  change (show SpaceModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 3 => ℝ) j)
    (∑ k : Fin 3,fderiv ℝ b x (endUnitAxis k) • endUnitAxis k) = _
  simp only [map_sum,map_smul,PiLp.proj_apply,horizon_appendix_axis_read,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem horizon_appendix_actual_flux_reads_same (G : Cov2) (b : SpaceModel → ℝ)
    (x : SpaceModel) (i : Fin 3) :
    horizonAppendixActualFlux G (horizonAppendixActualJet b x) i =
      (∑ j : Fin 3,horizonPhysicalGraphA G x i (b x) j * fderiv ℝ b x (nullAreaWrittenAxis j)) +
        horizonPhysicalGraphC G x i (b x) := by
  unfold horizonAppendixActualFlux
  simp only [horizon_appendix_actual_jet_reads_slope]; rfl

end
end EMClassification
#print axioms EMClassification.horizon_appendix_axis_same
#print axioms EMClassification.horizon_appendix_actual_flux_reads_same
