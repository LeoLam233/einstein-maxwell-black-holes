import TOD2_NORM_ACTUAL_STATIONARY_INVERSE_AND_HARMONIC_FLUX_R3

/-! Original §2: the stationary wave uses the actual γ divergence;
the original time coordinate sees minus the real shift divergence.
This is a local equality in one actual chart, before solving the
corrector equation or choosing the final harmonic coordinates. -/
namespace EMClassification
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def normOriginalActualWrittenWave (g:Cov2) (u:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ :=
  (chartVolumeDensity g x)⁻¹*
    (∑ i:Ix4,chartPartial (fun y=>∑ j:Ix4,originalHarmonicDensityInverse g y i j*
      chartPartial u y j) x i)

def normActualRestSpatialLaplacian
    (γ:SpaceTimeModel→Matrix (Fin 3) (Fin 3) ℝ) (u:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ :=
  (Real.sqrt (γ x).det)⁻¹*
    (∑ i:Fin 3,chartPartial
      (fun y=>Real.sqrt (γ y).det*(∑ j:Fin 3,((γ y)⁻¹) i j*chartPartial u y j.succ)) x i.succ)

def normActualRestShiftDivergence
    (γ:SpaceTimeModel→Matrix (Fin 3) (Fin 3) ℝ) (θ:SpaceTimeModel→Fin 3→ℝ)
    (x:SpaceTimeModel) : ℝ :=
  (Real.sqrt (γ x).det)⁻¹*
    (∑ i:Fin 3,chartPartial
      (fun y=>Real.sqrt (γ y).det*(∑ j:Fin 3,((γ y)⁻¹) i j*θ y j)) x i.succ)

theorem norm_actual_stationary_wave_reduces_to_same_gamma
    (g:Cov2) (f u:SpaceTimeModel→ℝ) (γ:SpaceTimeModel→Matrix (Fin 3) (Fin 3) ℝ)
    (θ:SpaceTimeModel→Fin 3→ℝ) (x:SpaceTimeModel)
    (nearG:∀ᶠ y in 𝓝 x,
      g y=normRestStationaryCovariant (f y) (γ y) (θ y) ∧ 0<f y ∧ 0<(γ y).det)
    (N:∀ᶠ y in 𝓝 x,(g y).det<0)
    (stationary:∀ᶠ y in 𝓝 x,chartPartial u y 0=0)
    (time:chartPartial (fun y=>∑ j:Ix4,originalHarmonicDensityInverse g y 0 j*chartPartial u y j) x 0=0) :
    normOriginalActualWrittenWave g u x=f x*normActualRestSpatialLaplacian γ u x := by
  have GX : g x=normRestStationaryCovariant (f x) (γ x) (θ x) := nearG.self_of_nhds.1
  have f0 : 0<f x := nearG.self_of_nhds.2.1
  have γ0 : 0<(γ x).det := nearG.self_of_nhds.2.2
  have N0 := N.self_of_nhds
  have D : chartVolumeDensity g x=(f x)⁻¹*Real.sqrt (γ x).det := by
    unfold chartVolumeDensity
    rw [abs_of_neg N0,GX]
    exact norm_actual_rest_stationary_volume_exact _ _ _ f0
  have A (i:Fin 3) : (fun y=>∑ j:Ix4,originalHarmonicDensityInverse g y i.succ j*chartPartial u y j)
      =ᶠ[𝓝 x] (fun y=>Real.sqrt (γ y).det*
        (∑ j:Fin 3,((γ y)⁻¹) i j*chartPartial u y j.succ)) := by
    filter_upwards [nearG,N,stationary] with y hy n sy
    have V : chartVolumeDensity g y=Real.sqrt (-(normRestStationaryCovariant (f y) (γ y) (θ y)).det) := by
      unfold chartVolumeDensity
      rw [abs_of_neg n,hy.1]
    obtain ⟨B,_⟩ := norm_actual_original_harmonic_density_columns (f y) (γ y) (θ y) hy.2.1 hy.2.2
    rw [Fin.sum_univ_succ,sy,mul_zero,zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (chartVolumeDensity g y*((g y)⁻¹) i.succ j.succ)*chartPartial u y j.succ=_
    rw [V,hy.1,B i j]
    ring
  have B (i:Fin 3) : chartPartial
      (fun y=>∑ j:Ix4,originalHarmonicDensityInverse g y i.succ j*chartPartial u y j) x i.succ=
      chartPartial (fun y=>Real.sqrt (γ y).det*
        (∑ j:Fin 3,((γ y)⁻¹) i j*chartPartial u y j.succ)) x i.succ := by
    exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis i.succ)) (A i).fderiv_eq
  unfold normOriginalActualWrittenWave normActualRestSpatialLaplacian
  rw [Fin.sum_univ_succ,time,zero_add,D]
  simp only [B,mul_inv_rev,inv_inv]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_wave_reduces_to_same_gamma
