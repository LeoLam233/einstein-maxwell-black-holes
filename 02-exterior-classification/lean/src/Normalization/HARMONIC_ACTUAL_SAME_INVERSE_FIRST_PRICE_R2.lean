import TOD2_NORM_HARMONIC_ACTUAL_SMALL_INVERSE_POSITIVE_JACOBIAN_R2

/-! Quantitative first derivative of the actual whole harmonic inverse.
No second inverse or a separate asymptotic Jacobian may be chosen. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_same_small_written_inverse_first_differential_price
    (U J:SpaceTimeModel→SpaceTimeModel) (V:Set SpaceTimeModel) (o:IsOpen V)
    (x:SpaceTimeModel) (X:x∈V)
    (DU:DifferentiableAt ℝ U (J x)) (DJ:DifferentiableAt ℝ J x)
    (I:∀y∈V,J y+U (J y)=y) (q:ℝ)
    (Q:‖fderiv ℝ U (J x)‖≤q) (q1:q<1) :
    let C:=fderiv ℝ J x
    let B:=fderiv ℝ U (J x)
    C-ContinuousLinearMap.id ℝ SpaceTimeModel= -(B.comp C) ∧
    ‖C‖≤(1-q)⁻¹ ∧
    ‖C-ContinuousLinearMap.id ℝ SpaceTimeModel‖≤‖B‖/(1-q) := by
  intro C B
  let A:=fun y:SpaceTimeModel=>y+U y
  let L:=ContinuousLinearMap.id ℝ SpaceTimeModel+B
  have dA : HasFDerivAt A L (J x) := (hasFDerivAt_id (𝕜:=ℝ) (J x)).add DU.hasFDerivAt
  have Ja := dA.comp x DJ.hasFDerivAt
  have E : A ∘ J =ᶠ[𝓝 x] (id:SpaceTimeModel→SpaceTimeModel) :=
    (o.eventually_mem X).mono fun y Y=>I y Y
  have T : L.comp C=ContinuousLinearMap.id ℝ SpaceTimeModel :=
    (Ja.congr_of_eventuallyEq E.symm).unique (hasFDerivAt_id (𝕜:=ℝ) x)
  have V (z:SpaceTimeModel) : C z+B (C z)=z := by
    have H:=congrArg (fun (F:SpaceTimeModel→L[ℝ]SpaceTimeModel)=>F z) T
    exact H
  have Same : C-ContinuousLinearMap.id ℝ SpaceTimeModel= -(B.comp C) := by
    apply ContinuousLinearMap.ext
    intro z
    change C z-z= -(B (C z))
    calc
      C z-z=C z-(C z+B (C z)) := congrArg (fun w=>C z-w) (V z).symm
      _=_ := by abel
  have hq : 0<1-q:=sub_pos.mpr q1
  have N : ‖C‖≤(1-q)⁻¹ := by
    apply C.opNorm_le_bound (inv_nonneg.mpr hq.le)
    intro z
    have W : C z=z-B (C z) := eq_sub_of_add_eq (V z)
    have R : ‖C z‖≤‖z‖+q*‖C z‖ := by
      calc
        ‖C z‖=‖z-B (C z)‖ := congrArg norm W
        _≤‖z‖+‖B (C z)‖ := norm_sub_le _ _
        _≤‖z‖+‖B‖*‖C z‖ := add_le_add le_rfl (B.le_opNorm (C z))
        _≤‖z‖+q*‖C z‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right Q (norm_nonneg (C z)))
    have h : ‖C z‖≤‖z‖/(1-q) := (le_div_iff₀ hq).mpr (by nlinarith only [R])
    simpa only [div_eq_mul_inv,mul_comm] using h
  refine ⟨Same,N,?_⟩
  rw [Same,norm_neg,div_eq_mul_inv]
  exact (ContinuousLinearMap.opNorm_comp_le B C).trans (mul_le_mul_of_nonneg_left N (norm_nonneg _))

end
end EMClassification
#print axioms EMClassification.norm_actual_same_small_written_inverse_first_differential_price
