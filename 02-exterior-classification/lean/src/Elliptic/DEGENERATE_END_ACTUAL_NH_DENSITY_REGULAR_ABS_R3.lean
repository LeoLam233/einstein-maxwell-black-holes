import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! The original near-horizon density proof uses the strictly
positive approximation z=√(v²+ε²), including at v=0. These
are its two genuine real derivatives and the uniform error,
with all constants independent of v. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

def actualNHRegularAbs (ε v : ℝ) : ℝ := Real.sqrt (v^2+ε^2)

theorem actualNH_regularAbs_pos (ε v : ℝ) (E : 0<ε) : 0<actualNHRegularAbs ε v :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos E))

theorem actualNH_regularAbs_sq (ε v : ℝ) : actualNHRegularAbs ε v^2=v^2+ε^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg v) (sq_nonneg ε))

theorem actualNH_regularAbs_true_first_derivative (ε v : ℝ) (E : 0<ε) :
    HasDerivAt (actualNHRegularAbs ε) (v/actualNHRegularAbs ε v) v := by
  have b : 0<v^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos E)
  have p : HasDerivAt (fun x : ℝ=>x^2+ε^2) (2*v) v := by
    have q : HasDerivAt (fun x : ℝ=>x^2) (2*v) v := by
      convert (hasDerivAt_id v).pow 2 using 1
      · rfl
      · norm_num
    exact q.add_const (ε^2)
  have W := (Real.hasDerivAt_sqrt b.ne').comp v p
  change HasDerivAt (actualNHRegularAbs ε) (_ : ℝ) v at W
  refine W.congr_deriv ?_
  change (1/(2*actualNHRegularAbs ε v))*(2*v)=v/actualNHRegularAbs ε v
  field_simp [(actualNH_regularAbs_pos ε v E).ne']

theorem actualNH_regularAbs_true_second_derivative (ε v : ℝ) (E : 0<ε) :
    HasDerivAt (fun x=>x/actualNHRegularAbs ε x) (ε^2/(actualNHRegularAbs ε v)^3) v := by
  let z := actualNHRegularAbs ε v
  have h : 0<z := actualNH_regularAbs_pos ε v E
  have d := (hasDerivAt_id v).div (actualNH_regularAbs_true_first_derivative ε v E) h.ne'
  refine d.congr_deriv ?_
  change (1*z-v*(v/z))/z^2=ε^2/z^3
  field_simp [h.ne']
  nlinarith only [actualNH_regularAbs_sq ε v]

theorem actualNH_regularAbs_stays_between_abs_and_abs_plus_param (ε v : ℝ) (E : 0<ε) :
    |v|≤actualNHRegularAbs ε v ∧ actualNHRegularAbs ε v≤|v|+ε := by
  have z := (actualNH_regularAbs_pos ε v E).le
  have Z := actualNH_regularAbs_sq ε v
  have V := sq_abs v
  have A := abs_nonneg v
  refine ⟨?_,?_⟩
  · by_contra! h
    have Q := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos A (actualNH_regularAbs_pos ε v E))
    nlinarith only [Z,V,Q,sq_nonneg ε]
  · by_contra! h
    have Q := mul_pos (sub_pos.mpr h) (show 0<actualNHRegularAbs ε v+(|v|+ε) by positivity)
    nlinarith only [Z,V,Q,mul_nonneg A E.le]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_regularAbs_true_first_derivative
#print axioms EMClassification.Tod4.actualNH_regularAbs_true_second_derivative
#print axioms EMClassification.Tod4.actualNH_regularAbs_stays_between_abs_and_abs_plus_param
