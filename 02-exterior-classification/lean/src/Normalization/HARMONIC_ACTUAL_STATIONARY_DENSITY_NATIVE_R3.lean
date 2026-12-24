import TOD2_NORM_HARMONIC_ORIGINAL_GAMMA_NATIVE_OPERATOR_R3
import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4

/-! Work directly with the original stationary flux density.
Its three spatial rows give the exact Euclidean perturbation;
no new reference/covariant metric is inserted. -/
namespace EMClassification
open Set Filter Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def normOriginalRestDensitySpatialCL : SpaceTimeModel→L[ℝ]SpaceModel :=
  ∑ i:Ix3,(PiLp.proj 2 (fun _ : Ix4=>ℝ) i.succ).smulRight (endUnitAxis i)

theorem norm_original_actual_rest_density_spatialCL_zero :
    normOriginalRestDensitySpatialCL (eAxis 0)=0 := by
  unfold normOriginalRestDensitySpatialCL
  rw [_root_.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have A : (eAxis 0 : SpaceTimeModel) i.succ=0 := by
    simp [eAxis,Fin.succ_ne_zero]
  change (eAxis 0 : SpaceTimeModel) i.succ • endUnitAxis i=0
  rw [A,zero_smul]

theorem norm_original_actual_rest_density_spatialCL_succ (j:Ix3) :
    normOriginalRestDensitySpatialCL (eAxis j.succ)=endUnitAxis j := by
  unfold normOriginalRestDensitySpatialCL
  rw [_root_.sum_apply]
  rw [Finset.sum_eq_single j]
  · change (eAxis j.succ : SpaceTimeModel) j.succ • endUnitAxis j=endUnitAxis j
    have E : (eAxis j.succ : SpaceTimeModel) j.succ=1 := by change (if j.succ=j.succ then 1 else (0:ℝ))=1;simp
    rw [E,one_smul]
  · intro i _ I
    change (eAxis j.succ : SpaceTimeModel) i.succ • endUnitAxis i=0
    have J : j.succ≠i.succ := fun h=>I (Fin.succ_injective _ h.symm)
    have E : (eAxis j.succ : SpaceTimeModel) i.succ=0 := by
      simp [eAxis,Ne.symm J]
    rw [E,zero_smul]
  · simp

theorem norm_original_actual_rest_density_first_Cartesian_axis
    (u:SpaceModel→ℝ) (z:SpaceTimeModel)
    (U:DifferentiableAt ℝ u (normOriginalRestDensitySpatialCL z)) :
    chartPartial (u ∘ normOriginalRestDensitySpatialCL) z 0=0 ∧
      ∀ i:Ix3,chartPartial (u ∘ normOriginalRestDensitySpatialCL) z i.succ=
         graphDir (endUnitAxis i) u (normOriginalRestDensitySpatialCL z) := by
  have H := U.hasFDerivAt.comp z normOriginalRestDensitySpatialCL.hasFDerivAt
  unfold chartPartial graphDir
  rw [H.fderiv]
  constructor
  · rw [ContinuousLinearMap.comp_apply,norm_original_actual_rest_density_spatialCL_zero,map_zero]
  · intro i
    rw [ContinuousLinearMap.comp_apply,norm_original_actual_rest_density_spatialCL_succ]

def normOriginalStationaryFluxDrift (A:SpaceModel→Matrix Ix4 Ix4 ℝ)
    (x:SpaceModel) (j:Ix4) : ℝ :=
  ∑ i:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j) x

def normOriginalStationaryFluxSecond (A:SpaceModel→Matrix Ix4 Ix4 ℝ)
    (x:SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>A x i.succ j.succ-(if i=j then 1 else 0)

theorem norm_original_stationary_spatial_flux_divergence_is_native
    (A:SpaceModel→Matrix Ix4 Ix4 ℝ) (u:SpaceModel→ℝ) (U:ContDiff ℝ 2 u)
    (x:SpaceModel) (D:∀i j:Ix3,DifferentiableAt ℝ (fun y=>A y i.succ j.succ) x) :
    (∑ i:Ix3,graphDir (endUnitAxis i)
      (fun y=>∑j:Ix3,A y i.succ j.succ*graphDir (endUnitAxis j) u y) x)=
    graphNewtonScalarLaplace u x+
      normOriginalHarmonicPerturbation (normOriginalStationaryFluxSecond A)
        (fun y j=>normOriginalStationaryFluxDrift A y j.succ) u x := by
  let G:=fun j=>graphDir (endUnitAxis j) u
  have GD (j:Ix3) : DifferentiableAt ℝ (G j) x :=
    ((U.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x
  have H (i j:Ix3) : graphDir (endUnitAxis i) (fun y=>A y i.succ j.succ*G j y) x=
      A x i.succ j.succ*graphDir (endUnitAxis i) (G j) x+
      graphDir (endUnitAxis i) (fun y=>A y i.succ j.succ) x*G j x := by
    unfold graphDir
    change fderiv ℝ ((fun y=>A y i.succ j.succ)*G j) x (endUnitAxis i)=_
    rw [((D i j).hasFDerivAt.mul (GD j).hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have sum (i:Ix3) : graphDir (endUnitAxis i) (fun y=>∑j:Ix3,A y i.succ j.succ*G j y) x=
      ∑ j:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j.succ*G j y) x := by
    unfold graphDir
    have Q (j:Ix3) (_:j∈(Finset.univ:Finset Ix3)) :
        DifferentiableAt ℝ (fun y=>A y i.succ j.succ*G j y) x := (D i j).mul (GD j)
    rw [fderiv_fun_sum Q,_root_.sum_apply]
  have L : (∑i:Ix3,graphDir (endUnitAxis i) (fun y=>∑j:Ix3,A y i.succ j.succ*G j y) x)=
      ∑i:Ix3,∑j:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j.succ*G j y) x :=
    Finset.sum_congr rfl (fun i _=>sum i)
  change (∑i:Ix3,graphDir (endUnitAxis i) (fun y=>∑j:Ix3,A y i.succ j.succ*G j y) x)=_
  rw [L]
  simp_rw [H,Finset.sum_add_distrib]
  unfold graphNewtonScalarLaplace normOriginalHarmonicPerturbation
    normOriginalStationaryFluxDrift normOriginalStationaryFluxSecond
  rw [←Finset.univ_product_univ,Finset.sum_product]
  simp_rw [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  have Id (i:Ix3) : (∑j:Ix3,(if i=j then 1 else 0)*
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x)=
        graphDir (endUnitAxis i) (graphDir (endUnitAxis i) u) x := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ J
      simp [Ne.symm J]
    · simp
  simp_rw [Id]
  have comm : (∑ i:Ix3,∑j:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j.succ) x*G j x)=
      ∑ j:Ix3,∑i:Ix3,graphDir (endUnitAxis i) (fun y=>A y i.succ j.succ) x*G j x := Finset.sum_comm
  rw [comm]
  unfold G
  ring

end
end EMClassification
#print axioms EMClassification.norm_original_actual_rest_density_spatialCL_succ
#print axioms EMClassification.norm_original_actual_rest_density_first_Cartesian_axis
#print axioms EMClassification.norm_original_stationary_spatial_flux_divergence_is_native
