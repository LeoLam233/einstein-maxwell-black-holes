import TOD6_HORIZON_APPENDIX_ACTUAL_FLUX_ADAPTER_R2

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem horizon_appendix_actual_flux_p_derivative
    (G : Cov2) (x : SpaceModel) (z : ℝ) (p : SpaceModel) (i : Fin 3)
    (hD : DifferentiableAt ℝ (fun J => horizonAppendixActualFlux G J i) (x,z,p))
    (a : SpaceModel) :
    fderiv ℝ (fun J => horizonAppendixActualFlux G J i) (x,z,p) (0,0,a) =
      ∑ j : Fin 3,horizonPhysicalGraphA G x i z j*a j := by
  let γ := fun t : ℝ => (x,z,p+t • a)
  have hγ₀ : γ 0 = (x,z,p) := by simp [γ]
  have hγ : HasDerivAt γ (0,0,a) 0 := by
    have h' := (hasDerivAt_id (0:ℝ)).smul_const a
    have hp : HasDerivAt (fun t : ℝ => p+t • a) a 0 := by simpa only [id_eq,one_smul] using h'.const_add p
    have hz := (hasDerivAt_const (0:ℝ) z).prodMk hp
    exact (hasDerivAt_const (0:ℝ) x).prodMk hz
  have hD' := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hExact : HasDerivAt (fun t => horizonAppendixActualFlux G (γ t) i)
      (∑ j : Fin 3,horizonPhysicalGraphA G x i z j * a j) 0 := by
    have hJ (j : Fin 3) : HasDerivAt (fun t : ℝ =>
        horizonPhysicalGraphA G x i z j * (p j+t*a j))
        (horizonPhysicalGraphA G x i z j*a j) 0 := by
      simpa only [id_eq,one_mul] using
        (((hasDerivAt_id (0:ℝ)).mul_const (a j)).const_add (p j)).const_mul (horizonPhysicalGraphA G x i z j)
    have hS := ((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hJ j))).add_const (horizonPhysicalGraphC G x i z)
    convert hS using 1
    ext t
    unfold horizonAppendixActualFlux
    change (∑ j : Fin 3, horizonPhysicalGraphA G x i z j * (p+t • a) j)+_ = _
    apply congrArg (fun q : ℝ => q + horizonPhysicalGraphC G x i z)
    apply Finset.sum_congr rfl
    intro j _
    rfl
  exact hD'.unique hExact

theorem horizon_appendix_actual_flux_p_column
    (G : Cov2) (x : SpaceModel) (z : ℝ) (p : SpaceModel) (i j : Fin 3)
    (hD : DifferentiableAt ℝ (fun J => horizonAppendixActualFlux G J i) (x,z,p)) :
    fderiv ℝ (fun J => horizonAppendixActualFlux G J i) (x,z,p) (0,0,endUnitAxis j) =
      horizonPhysicalGraphA G x i z j := by
  rw [horizon_appendix_actual_flux_p_derivative G x z p i hD]
  simp [horizon_appendix_axis_read,mul_ite]

end
end EMClassification
#print axioms EMClassification.horizon_appendix_actual_flux_p_column
