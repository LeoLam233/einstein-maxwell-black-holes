import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2

/-! A non-isometric constant rest change carries the true two
ordinary derivatives, with explicit one/two powers of the
fixed operator norm and no asymptotic losses. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

theorem norm_actual_fixed_linear_scalar_ordinary_weighted_jet
    (Q:E→L[ℝ]E) (f:E→ℝ) (c:ℝ) (x:E) (a b d:ℝ)
    (J:NormWeightedCartesianJet f c (Q x) a b d) :
    NormWeightedCartesianJet (fun y=>f (Q y)) c x a (3*‖Q‖*b) (9*‖Q‖^2*d) := by
  let L:=‖Q‖
  have L0 : 0≤L := norm_nonneg Q
  have coord (i j:Ix3) : |Q (endUnitAxis i) j|≤L :=
    (norm_actual_spatial_coordinate_abs_le _ _).trans ((Q.le_opNorm (endUnitAxis i)).trans_eq
      (by rw [norm_original_end_axis_unit,mul_one]))
  refine ⟨ContDiffAt.comp (g:=f) (f:=Q) x J.reg Q.contDiff.contDiffAt,J.value,?_,?_⟩
  · intro i
    rw [(norm_actual_rotate_scalar_ordinary_partials f Q x (endUnitAxis i) (endUnitAxis i) J.reg).1,norm_actual_ordinary_axis_read]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑_k:Ix3,L*b := Finset.sum_le_sum (fun k _=>by
        rw [abs_mul];exact mul_le_mul (coord i k) (J.first k) (abs_nonneg _) L0)
      _=_ := by simp;ring
  · intro i j
    rw [(norm_actual_rotate_scalar_ordinary_partials f Q x (endUnitAxis i) (endUnitAxis j) J.reg).2,
      norm_actual_ordinary_double_axis_read f (Q x) _ _ J.reg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑k:Ix3,∑l:Ix3,|Q (endUnitAxis i) k*Q (endUnitAxis j) l*
          D (D f (endUnitAxis k)) (endUnitAxis l) (Q x)| :=
        Finset.sum_le_sum (fun k _=>Finset.abs_sum_le_sum_abs _ _)
      _≤∑_k:Ix3,∑_l:Ix3,L^2*d := Finset.sum_le_sum (fun k _=>Finset.sum_le_sum (fun l _=>by
        rw [abs_mul,abs_mul,pow_two]
        exact mul_le_mul (mul_le_mul (coord i k) (coord j l) (abs_nonneg _) L0)
          (J.second k l) (abs_nonneg _) (mul_nonneg L0 L0)))
      _=_ := by simp;ring

theorem norm_actual_fixed_inverse_linear_old_end_power_to_new_radius
    (Q:E≃L[ℝ]E) (x:E) (p:ℝ) (P:0≤p) (R:1≤‖Q x‖) :
    ‖Q x‖^(-p)≤(1+‖Q.symm.toContinuousLinearMap‖)^p*(1+‖x‖)^(-p) := by
  let r:=‖Q x‖
  let ρ:=1+‖x‖
  let L:=‖Q.symm.toContinuousLinearMap‖
  have r0 : 0<r := zero_lt_one.trans_le R
  have ρ0 : 0<ρ := by unfold ρ;positivity
  have ee : ‖x‖≤L*r := by
    simpa only [ContinuousLinearEquiv.coe_coe,Q.symm_apply_apply,r,L] using
      Q.symm.toContinuousLinearMap.le_opNorm (Q x)
  have B : ρ≤(1+L)*r := by
    change 1≤r at R
    calc
      ρ=1+‖x‖ := rfl
      _≤r+L*r := add_le_add R ee
      _=(1+L)*r := by ring
  have Q0 : 0≤1+L := by unfold L;positivity
  have H : r⁻¹≤(1+L)*ρ⁻¹ := by
    calc
      _=ρ*r⁻¹*ρ⁻¹ := by field_simp [r0.ne',ρ0.ne']
      _≤((1+L)*r)*r⁻¹*ρ⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right B (inv_nonneg.mpr r0.le)) (inv_nonneg.mpr ρ0.le)
      _=_ := by field_simp [r0.ne',ρ0.ne']
  have h := Real.rpow_le_rpow (inv_nonneg.mpr r0.le) H P
  rwa [Real.mul_rpow Q0 (inv_nonneg.mpr ρ0.le),Real.inv_rpow r0.le,Real.inv_rpow ρ0.le,
    ←Real.rpow_neg r0.le,←Real.rpow_neg ρ0.le] at h

end
end EMClassification
#print axioms EMClassification.norm_actual_fixed_linear_scalar_ordinary_weighted_jet
#print axioms EMClassification.norm_actual_fixed_inverse_linear_old_end_power_to_new_radius

