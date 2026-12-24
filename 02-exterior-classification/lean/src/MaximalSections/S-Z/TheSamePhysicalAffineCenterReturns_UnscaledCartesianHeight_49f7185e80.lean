import TOD4_GRAPH_ACTUAL_OUTER_SMALL_HEIGHT_WORD_DECAY_RETURN_R3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel

/-- Returning from the original physical centered dilation costs
precisely one extra length factor for the second derivative.
This is the same height in its actual ADM Cartesian coordinates,
not a new function written on the original end. -/
theorem c30rTod5_the_same_affine_harmonic_center_returns_the_true_first_and_second_derivative_prices_to_its_original_cartesian_height
    (v:V→ℝ)(q:V)(r C:ℝ)(rp:0<r)(C0:0≤C)
    (O W:Set V)(Oo:IsOpen O)(Wo:IsOpen W)(zero:0∈W)
    (m:MapsTo (actualGraphOuterDilation q (r/128)) W O)(vS:ContDiffOn ℝ ∞ v O):
    let h:=fun x:V=>(r/128)⁻¹*v (actualGraphOuterDilation q (r/128) x)
    (∀i:Ix3,|graphDir (endUnitAxis i) h 0|≤C*r⁻¹) →
    (∀i j:Ix3,|graphCoreHessian h 0 i j|≤C*r⁻¹) →
    (∀i:Ix3,|graphDir (endUnitAxis i) v q|≤(128*C)/r) ∧
    ∀i j:Ix3,|graphCoreHessian v q i j|≤(128*C)/r^2:=by
  intro h A B
  let e:=r/128
  have ep:0<e:=div_pos rp (by norm_num)
  have p:C*r⁻¹=(C/128)/e:=by dsimp [e];field_simp [rp.ne'] <;> ring
  have at0:actualGraphOuterDilation q e 0=q:=by simp [actualGraphOuterDilation]
  have one(i:Ix3):|graphDir (endUnitAxis i) v q|≤C/r:=by
    have b:=A i
    rw [p] at b
    have d:=actualGraph_same_scaled_linear_height_budget_returns_native_word q e (C/128) ep
      v O W Oo Wo m vS 0 zero [i] b
    rw [at0] at d
    change |graphDir (endUnitAxis i) v q|≤(C/128)/e^1 at d
    refine d.trans_eq ?_
    dsimp [e];field_simp [rp.ne'] <;> ring
  refine ⟨fun i=>(one i).trans (div_le_div_of_nonneg_right (by linarith only [C0]) rp.le),?_⟩
  intro i j
  have b:=B i j
  rw [p] at b
  have d:=actualGraph_same_scaled_linear_height_budget_returns_native_word q e (C/128) ep
    v O W Oo Wo m vS 0 zero [i,j] b
  rw [at0] at d
  change |graphCoreHessian v q i j|≤(C/128)/e^2 at d
  refine d.trans_eq ?_
  dsimp [e];field_simp [rp.ne'] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_affine_harmonic_center_returns_the_true_first_and_second_derivative_prices_to_its_original_cartesian_height
