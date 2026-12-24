import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_SPATIAL_CLASSICAL_TO_SMOOTH_R2
import TOD2_NORM_HARMONIC_ACTUAL_ALL_FOUR_DENSITY_WAVES_R4
import TOD2_NORM_HARMONIC_ACTUAL_TRUE_NATIVE_C1_SOURCE_R6

/-! No independent regularity theorem for a fictitious coordinate
function: the C² original four-wave correction is read as the
same spatial-density divergence, then is smooth there. -/
namespace EMClassification
open Set Filter TopologicalSpace Tod4
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def normOriginalRestDensityTimeZero (x:SpaceModel) : SpaceTimeModel :=
  ∑i:Ix3,x i • eAxis i.succ

theorem norm_actual_original_density_timeZero_reads_same_X (x:SpaceModel) :
    normOriginalRestDensitySpatialCL (normOriginalRestDensityTimeZero x)=x := by
  unfold normOriginalRestDensityTimeZero
  rw [map_sum]
  simp_rw [map_smul,norm_original_actual_rest_density_spatialCL_succ]
  apply PiLp.ext
  intro j
  let P:=normActualEuclideanAxisProjection j
  change P (∑i:Ix3,x i • endUnitAxis i)=x j
  rw [map_sum,Finset.sum_eq_single j]
  · rw [map_smul]
    simp [P,normActualEuclideanAxisProjection,endUnitAxis]
  · intro i _ I
    rw [map_smul]
    simp [P,normActualEuclideanAxisProjection,endUnitAxis,I]
  · simp

set_option maxHeartbeats 1500000 in
theorem norm_original_actual_solved_native_four_waves_are_smooth_on_same_end
    (g:Cov2) (D:SpaceModel→Matrix Ix4 Ix4 ℝ) (O:Opens SpaceModel)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun y=>D y i j) O)
    (Sym:∀x∈O,∀i j:Ix3,D x i.succ j.succ=D x j.succ i.succ)
    (Close:∀x∈O,∀i j:Ix3,|D x i.succ j.succ-(if i=j then 1 else 0)|≤1/6)
    (N:∀z:SpaceTimeModel,normOriginalRestDensitySpatialCL z∈O→(g z).det<0)
    (J:∀z:SpaceTimeModel,normOriginalRestDensitySpatialCL z∈O→
      ∀i j,originalHarmonicDensityInverse g z i j=D (normOriginalRestDensitySpatialCL z) i j)
    (u:SpaceModel→ℝ) (k:Ix4) (U:ContDiff ℝ 2 u)
    (W:∀z:SpaceTimeModel,normOriginalRestDensitySpatialCL z∈O→
      normOriginalActualWrittenWave g (normOriginalRestCorrectedCoordinate k u) z=0) :
    ContDiffOn ℝ ∞ u O := by
  let A:=fun (i j:Ix3) y=>D y i.succ j.succ
  let f:=fun y=> -normOriginalStationaryFluxDrift D y k
  have S' (i:Ix3) : ContDiffOn ℝ ∞ (graphDir (endUnitAxis i) (fun y=>D y i.succ k)) O :=
    ((S i.succ k).fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const
  have F : ContDiffOn ℝ ∞ f O := (ContDiffOn.sum (fun i (_:i∈(Finset.univ:Finset Ix3))=>S' i)).neg
  refine norm_original_actual_harmonic_spatial_same_solution_smooth O A f u
    (fun i j=>S i.succ j.succ) Sym (fun y Y v=>norm_actual_harmonic_density_close_identity_uniform_ellipticity
      (fun i j=>A i j y) (Close y Y) v) F U ?_
  intro x X
  let z:=normOriginalRestDensityTimeZero x
  have Zx : normOriginalRestDensitySpatialCL z=x := norm_actual_original_density_timeZero_reads_same_X x
  have Z : normOriginalRestDensitySpatialCL z∈O := Zx.symm ▸ X
  have Q := W z Z
  have Eg : ∀ᶠ w in 𝓝 z,∀i j,originalHarmonicDensityInverse g w i j=
      D (normOriginalRestDensitySpatialCL w) i j := by
    have Op : IsOpen (normOriginalRestDensitySpatialCL ⁻¹' (O:Set SpaceModel)) :=
      O.isOpen.preimage normOriginalRestDensitySpatialCL.continuous
    exact (show ∀ᶠ y in 𝓝 z,normOriginalRestDensitySpatialCL y∈O from Op.mem_nhds Z).mono J
  have Sx (i j:Ix4) : DifferentiableAt ℝ (fun y=>D y i j) (normOriginalRestDensitySpatialCL z) :=
    ((S i j _ Z).contDiffAt (O.isOpen.mem_nhds Z)).differentiableAt (by simp)
  rw [norm_original_actual_stationary_corrected_four_wave_eq g D u z k U Eg Sx] at Q
  rw [Zx] at Q
  have V : (chartVolumeDensity g z)⁻¹≠0 := by
    unfold chartVolumeDensity
    exact inv_ne_zero ((Real.sqrt_pos.mpr (abs_pos.mpr (N z Z).ne)).ne')
  have QE := (mul_eq_zero.mp Q).resolve_left V
  change (∑j:Ix3,graphDir (endUnitAxis j) (fun y=>∑i:Ix3,D y j.succ i.succ*
    graphDir (endUnitAxis i) u y) x)=f x
  rw [norm_original_stationary_spatial_flux_divergence_is_native D u U x
    (fun i j=>Zx ▸ Sx i.succ j.succ)]
  unfold f
  linarith only [QE]

end
end EMClassification
#print axioms EMClassification.norm_actual_original_density_timeZero_reads_same_X
#print axioms EMClassification.norm_original_actual_solved_native_four_waves_are_smooth_on_same_end

