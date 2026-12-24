import TOD2_NORM_HARMONIC_ACTUAL_RELATIVE_COFACTOR_DENSITY_R6
import TOD2_NORM_HARMONIC_ACTUAL_STATIONARY_DENSITY_NATIVE_R3
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! Smoothness and identity of the same actual density. The
stationary space representative is a restriction of the physical
four-dimensional density, not a new auxiliary metric. -/
namespace EMClassification
open Set Filter
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_original_rest_flat_density_spatial_slots (i j:Ix3) :
    originalRestFlatMetric i.succ j.succ=(if i=j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> simp [originalRestFlatMetric]

theorem norm_actual_same_physical_cofactor_density_smooth
    (G:SpaceModel→Matrix Ix4 Ix4 ℝ) (O:Set SpaceModel)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>G y i j) O)
    (N:∀x∈O,(G x).det<0) (i j:Ix4) :
    ContDiffOn ℝ ∞ (fun y=>normActualWrittenLorentzDensity G y i j) O := by
  have C : ContDiffOn ℝ ∞ (fun y=>Real.sqrt (-(G y).det)) O :=
    (actualMatrix_det_contDiffOn O G S).neg.sqrt (fun x X=>(neg_pos.mpr (N x X)).ne')
  have I := actualMatrix_inverse_coefficient_contDiffOn O G S (fun x X=>(N x X).ne) i j
  refine (C.mul I).congr ?_
  intro x X
  rw [norm_actual_written_Lorentz_density_is_original_inverse_times_volume G x i j (N x X),abs_of_neg (N x X)]

theorem norm_actual_physical_density_on_original_stationary_sweep
    (g:Cov2) (G:SpaceModel→Matrix Ix4 Ix4 ℝ) (O:Set SpaceModel)
    (N:∀x∈O,(G x).det<0)
    (same:∀z:SpaceTimeModel,normOriginalRestDensitySpatialCL z∈O→
      g z=G (normOriginalRestDensitySpatialCL z)) (z:SpaceTimeModel)
    (Z:normOriginalRestDensitySpatialCL z∈O) (i j:Ix4) :
    originalHarmonicDensityInverse g z i j=
      normActualWrittenLorentzDensity G (normOriginalRestDensitySpatialCL z) i j := by
  rw [norm_actual_written_Lorentz_density_is_original_inverse_times_volume G _ i j (N _ Z)]
  unfold originalHarmonicDensityInverse chartVolumeDensity
  rw [same z Z]

end
end EMClassification
#print axioms EMClassification.norm_actual_original_rest_flat_density_spatial_slots
#print axioms EMClassification.norm_actual_same_physical_cofactor_density_smooth
#print axioms EMClassification.norm_actual_physical_density_on_original_stationary_sweep
