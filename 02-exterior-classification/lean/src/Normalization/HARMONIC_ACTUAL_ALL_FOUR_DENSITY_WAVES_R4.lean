import TOD2_NORM_HARMONIC_ACTUAL_STATIONARY_DENSITY_NATIVE_R3
import TOD2_NORM_ACTUAL_HARMONIC_WAVE_FROM_STATIONARY_BLOCK_R5

/-! All four actual harmonic coordinate equations, including the
time coordinate, in one true original stationary chart. The
zeroth drift is the divergence of its own original mixed density. -/
namespace EMClassification
open Set Filter Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def normOriginalRestCorrectedCoordinate (k:Ix4) (u:SpaceModel→ℝ) (z:SpaceTimeModel) : ℝ :=
  axisRead k z+u (normOriginalRestDensitySpatialCL z)

set_option maxHeartbeats 1400000 in
theorem norm_original_actual_stationary_corrected_four_wave_eq
    (g:Cov2) (A:SpaceModel→Matrix Ix4 Ix4 ℝ) (u:SpaceModel→ℝ)
    (Z:SpaceTimeModel) (k:Ix4) (U:ContDiff ℝ 2 u)
    (E:∀ᶠ z in 𝓝 Z,∀ i j,originalHarmonicDensityInverse g z i j=
      A (normOriginalRestDensitySpatialCL z) i j)
    (D:∀i j:Ix4,DifferentiableAt ℝ (fun y=>A y i j) (normOriginalRestDensitySpatialCL Z)) :
    let x:=normOriginalRestDensitySpatialCL Z
    normOriginalActualWrittenWave g (normOriginalRestCorrectedCoordinate k u) Z=
      (chartVolumeDensity g Z)⁻¹*(
        normOriginalStationaryFluxDrift A x k+graphNewtonScalarLaplace u x+
        normOriginalHarmonicPerturbation (normOriginalStationaryFluxSecond A)
          (fun y j=>normOriginalStationaryFluxDrift A y j.succ) u x) := by
  intro x
  let P:=normOriginalRestDensitySpatialCL
  let v:=normOriginalRestCorrectedCoordinate k u
  let G:=fun j=>graphDir (endUnitAxis j) u
  let R:=fun i y=>∑j:Ix3,A y i j.succ*G j y
  let J:=fun i y=>A y i k+R i y
  have GD (j:Ix3) : DifferentiableAt ℝ (G j) x :=
    ((U.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
  have RD (i:Ix4) : DifferentiableAt ℝ (R i) x :=
    DifferentiableAt.fun_sum (fun j _=>(D i j.succ).mul (GD j))
  have JD (i:Ix4) : DifferentiableAt ℝ (J i) x := (D i k).add (RD i)
  have d (z:SpaceTimeModel) (j:Ix4) : chartPartial v z j=
      (if k=j then 1 else 0)+chartPartial (u ∘ P) z j := by
    have H := (axisRead k).hasFDerivAt.add
      ((U.differentiable (by norm_num) (P z)).hasFDerivAt.comp z P.hasFDerivAt)
    unfold chartPartial
    change (fderiv ℝ ((axisRead k : SpaceTimeModel→ℝ)+(u ∘ P)) z) (eAxis j)=_
    rw [H.fderiv,add_apply]
    rw [((U.differentiable (by norm_num) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv]
    rfl
  have F (i:Ix4) :
      (fun z=>∑ j:Ix4,originalHarmonicDensityInverse g z i j*chartPartial v z j)
        =ᶠ[𝓝 Z] (J i) ∘ P := E.mono (fun z Ez=>by
    change (∑ j:Ix4,originalHarmonicDensityInverse g z i j*chartPartial v z j)=J i (P z)
    simp_rw [Ez,d,mul_add,Finset.sum_add_distrib]
    have S : (∑j:Ix4,A (P z) i j*(if k=j then 1 else 0))=A (P z) i k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ N
        simp [Ne.symm N]
      · simp
    rw [S,Fin.sum_univ_succ]
    have Q := norm_original_actual_rest_density_first_Cartesian_axis u z
      (U.differentiable (by norm_num) _)
    rw [Q.1,mul_zero,zero_add]
    change A (P z) i k+(∑j:Ix3,A (P z) i j.succ*chartPartial (u ∘ P) z j.succ)=
      A (P z) i k+(∑j:Ix3,A (P z) i j.succ*G j (P z))
    apply congrArg (fun r:ℝ=>A (P z) i k+r)
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun r:ℝ=>A (P z) i j.succ*r) (Q.2 j))
  have W (i:Ix4) : chartPartial
      (fun z=>∑j:Ix4,originalHarmonicDensityInverse g z i j*chartPartial v z j) Z i=
      chartPartial ((J i) ∘ P) Z i := by
    exact congrArg (fun D:SpaceTimeModel→L[ℝ]ℝ=>D (eAxis i)) (F i).fderiv_eq
  have P0 : chartPartial ((J 0) ∘ P) Z 0=0 :=
    (norm_original_actual_rest_density_first_Cartesian_axis (J 0) Z (JD 0)).1
  have Pi (i:Ix3) : chartPartial ((J i.succ) ∘ P) Z i.succ=
      graphDir (endUnitAxis i) (J i.succ) x :=
    (norm_original_actual_rest_density_first_Cartesian_axis (J i.succ) Z (JD i.succ)).2 i
  unfold normOriginalActualWrittenWave
  change (chartVolumeDensity g Z)⁻¹*
    (∑ i:Ix4,chartPartial (fun z=>∑j:Ix4,originalHarmonicDensityInverse g z i j*chartPartial v z j) Z i)=_
  simp_rw [W]
  rw [Fin.sum_univ_succ,P0,zero_add]
  simp_rw [Pi]
  have Q (i:Ix3) : graphDir (endUnitAxis i) (J i.succ) x=
      graphDir (endUnitAxis i) (fun y=>A y i.succ k) x+graphDir (endUnitAxis i) (R i.succ) x := by
    unfold graphDir
    change fderiv ℝ ((fun y=>A y i.succ k)+(R i.succ)) x (endUnitAxis i)=_
    rw [((D i.succ k).hasFDerivAt.add (RD i.succ).hasFDerivAt).fderiv,add_apply]
  simp_rw [Q,Finset.sum_add_distrib]
  change (chartVolumeDensity g Z)⁻¹*(normOriginalStationaryFluxDrift A x k+
    (∑i:Ix3,graphDir (endUnitAxis i)
      (fun y=>∑j:Ix3,A y i.succ j.succ*graphDir (endUnitAxis j) u y) x))=_
  rw [norm_original_stationary_spatial_flux_divergence_is_native A u U x (fun i j=>D i.succ j.succ)]
  ring

end
end EMClassification
#print axioms EMClassification.norm_original_actual_stationary_corrected_four_wave_eq
