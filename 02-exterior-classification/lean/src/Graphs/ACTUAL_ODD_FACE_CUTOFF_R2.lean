import TOD4_GRAPH_ACTUAL_ODD_FACE_SLAB_R3
import TOD6_HORIZON_MOSER_RADIAL_CUTOFF_R2

/-! Real smooth one-sided face switch. Its ε⁻¹ derivative
is paid by the same linearly vanishing odd test on the strip. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceNormalCLM : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) 0

def actualGraphFaceHalfSwitch (ε : ℝ) (x : SpaceModel) : ℝ :=
  Real.smoothTransition (ε⁻¹*x 0-1)

theorem actualGraphFaceHalfSwitch_zero
    (ε : ℝ) (hε : 0<ε) (x : SpaceModel) (h : x 0≤ε) :
    actualGraphFaceHalfSwitch ε x=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  change ε⁻¹*x 0-1≤0
  rw [←div_eq_inv_mul,sub_nonpos,div_le_iff₀ hε,one_mul]
  exact h

theorem actualGraphFaceHalfSwitch_smooth (ε : ℝ) : ContDiff ℝ ∞ (actualGraphFaceHalfSwitch ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul actualGraphFaceNormalCLM.contDiff).sub contDiff_const)

theorem actualGraphFaceHalfSwitch_plateau
    (ε : ℝ) (hε : 0<ε) (x : SpaceModel) (h : 2*ε<x 0) :
    actualGraphFaceHalfSwitch ε=ᶠ[𝓝 x] fun _=>(1:ℝ) := by
  have c : ContinuousAt (fun y : SpaceModel=>y 0) x := actualGraphFaceNormalCLM.continuous.continuousAt
  filter_upwards [c.eventually (Ioi_mem_nhds h)] with y hy
  apply Real.smoothTransition.one_of_one_le
  change 1≤ε⁻¹*y 0-1
  rw [←div_eq_inv_mul]
  have b := (lt_div_iff₀ hε).2 hy
  linarith only [b]

theorem actualGraphFaceHalfSwitch_has_bound (ε : ℝ) (x : SpaceModel) :
    0≤actualGraphFaceHalfSwitch ε x ∧ actualGraphFaceHalfSwitch ε x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actualGraphFaceHalfSwitch_support_half_gt
    (ε : ℝ) (hε : 0<ε) :
    tsupport (actualGraphFaceHalfSwitch ε)⊆{x : SpaceModel|ε≤x 0} := by
  apply closure_minimal _ (isClosed_le continuous_const actualGraphFaceNormalCLM.continuous)
  intro x hx
  by_contra q
  exact hx (actualGraphFaceHalfSwitch_zero ε hε x (lt_of_not_ge q).le)

theorem actualGraphFaceHalfSwitch_deriv_support_and_price_with
    (ε : ℝ) (hε : 0<ε) (K : ℝ) (_K₀ : 0≤K)
    (KB : ∀ t : ℝ,|deriv Real.smoothTransition t|≤K) :
    let χ := actualGraphFaceHalfSwitch ε
    ∀ x j,|fderiv ℝ χ x (endUnitAxis j)|≤K/ε ∧
      ((x 0<ε ∨ 2*ε<x 0)→fderiv ℝ χ x (endUnitAxis j)=0) := by
  intro χ x j
  constructor
  · let L := ε⁻¹ • actualGraphFaceNormalCLM
    let p := fun x : SpaceModel=>ε⁻¹*x 0-1
    have hp : HasFDerivAt p L x := ((L.hasFDerivAt (x:=x)).sub_const 1)
    have hf := Real.smoothTransition.contDiff.differentiable (n:=1) (by norm_num) (p x)
    have h := (hf.hasDerivAt.hasFDerivAt.comp x hp).fderiv
    change |fderiv ℝ (Real.smoothTransition∘p) x (endUnitAxis j)|≤K/ε
    rw [h,ContinuousLinearMap.comp_apply]
    change |(ε⁻¹*endUnitAxis j 0)*deriv Real.smoothTransition (p x)|≤K/ε
    have e : |endUnitAxis j 0|≤1 := by
      by_cases j₀ : j=0
      · subst j; simp [endUnitAxis]
      · simp [endUnitAxis,j₀]
    calc
      _ = ε⁻¹*(|endUnitAxis j 0| * |deriv Real.smoothTransition (p x)|) := by rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hε),mul_assoc]
      _ ≤ ε⁻¹*(1*K) := mul_le_mul_of_nonneg_left
        (mul_le_mul e (KB _) (abs_nonneg _) zero_le_one) (inv_nonneg.mpr hε.le)
      _ = _ := by rw [one_mul,div_eq_inv_mul]
  · intro hx
    rcases hx with h|h
    · have c : ContinuousAt (fun y : SpaceModel=>y 0) x := actualGraphFaceNormalCLM.continuous.continuousAt
      have q : χ=ᶠ[𝓝 x] fun _=>(0:ℝ) :=
        (c.eventually (Iio_mem_nhds h)).mono (fun y hy=>actualGraphFaceHalfSwitch_zero ε hε y hy.le)
      rw [q.fderiv_eq,fderiv_const_apply]
      rfl
    · have q := actualGraphFaceHalfSwitch_plateau ε hε x h
      change fderiv ℝ (actualGraphFaceHalfSwitch ε) x (endUnitAxis j)=0
      rw [q.fderiv_eq,fderiv_const_apply]
      rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceHalfSwitch_zero
#print axioms EMClassification.Tod4.actualGraphFaceHalfSwitch_smooth
#print axioms EMClassification.Tod4.actualGraphFaceHalfSwitch_plateau
#print axioms EMClassification.Tod4.actualGraphFaceHalfSwitch_has_bound
#print axioms EMClassification.Tod4.actualGraphFaceHalfSwitch_support_half_gt
#print axioms EMClassification.Tod4.actualGraphFaceHalfSwitch_deriv_support_and_price_with