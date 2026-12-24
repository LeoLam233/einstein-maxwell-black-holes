import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L5070–5074: pass from a true strong local L² limit and
vanishing positive defect to pointwise vanishing of the geometric
coefficient. The norm of a nonzero parallel limit is the positive
function in this call. -/
namespace EMClassification.Tod3.SpinRigidity

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem defect_zero_from_strong_amplitude {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {P q₀ : X→ℝ} {q : ℕ→X→ℝ}
    (Pc : Continuous P) (qc : Continuous q₀) (Pn : ∀ x,0≤P x) (qp : ∀ x,0<q₀ x)
    (open_pos : ∀ U : Set X, IsOpen U → U.Nonempty → 0<μ U)
    (q₀i : Integrable (fun x => q₀ x^2) μ)
    (eI : ∀ j,Integrable (fun x => (q j x-q₀ x)^2) μ)
    (pI : ∀ j,Integrable (fun x => P x*(q j x)^2) μ)
    (err : Tendsto (fun j => ∫ x, (q j x-q₀ x)^2 ∂μ) atTop (𝓝 0))
    (defect : Tendsto (fun j => ∫ x, P x*(q j x)^2 ∂μ) atTop (𝓝 0)) :
    ∀ x,P x=0 := by
  intro x
  by_contra h
  have p : 0<P x := lt_of_le_of_ne (Pn x) (Ne.symm h)
  let a := q₀ x/2
  let c := P x/2
  let U : Set X := {y | a<q₀ y} ∩ {y | c<P y}
  have ac : 0<a := half_pos (qp x)
  have cc : 0<c := half_pos p
  have ox : IsOpen U := (isOpen_lt continuous_const qc).inter (isOpen_lt continuous_const Pc)
  have xU : x∈U := ⟨by dsimp [a] at *; linarith only [qp x],by dsimp [c] at *; linarith only [p]⟩
  have vol : 0<μ.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (open_pos U ox ⟨x,xU⟩).ne' (measure_ne_top μ U)
  have qmin : a^2*μ.real U ≤ ∫ y in U,q₀ y^2 ∂μ := by
    have b := setIntegral_mono_on (f:=fun _ : X=>a^2) (g:=fun y => q₀ y^2)
      (integrable_const _).integrableOn q₀i.integrableOn ox.measurableSet
      (fun y yU => pow_le_pow_left₀ ac.le (le_of_lt yU.1) 2)
    simpa [mul_comm] using b
  have key (j : ℕ) : a^2*μ.real U ≤
      2*(∫ y, (q j y-q₀ y)^2 ∂μ)+(2/c)*(∫ y,P y*(q j y)^2 ∂μ) := by
    let F : X→ℝ := fun y => 2*(q j y-q₀ y)^2
    let G : X→ℝ := fun y => (2/c)*(P y*(q j y)^2)
    have fI : Integrable F μ := (eI j).const_mul 2
    have gI : Integrable G μ := (pI j).const_mul (2/c)
    have m : (∫ y in U,q₀ y^2 ∂μ)≤∫ y in U,F y+G y ∂μ := by
      apply setIntegral_mono_on q₀i.integrableOn (fI.add gI).integrableOn ox.measurableSet
      intro y yu
      have yy : 2≤(2/c)*P y := by
        have u : c≤P y := yu.2.le
        have H := mul_le_mul_of_nonneg_left u (div_nonneg (show (0:ℝ) ≤ 2 by norm_num) cc.le)
        rw [div_mul_cancel₀ _ cc.ne'] at H
        exact H
      have yy' := mul_le_mul_of_nonneg_right yy (sq_nonneg (q j y))
      change q₀ y^2≤2*(q j y-q₀ y)^2+(2/c)*(P y*(q j y)^2)
      nlinarith only [yy',sq_nonneg (2*q j y-q₀ y)]
    have fb : (∫ y in U,F y ∂μ)≤∫ y,F y ∂μ := by
      refine setIntegral_le_integral fI (Eventually.of_forall fun y=> ?_)
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    have gb : (∫ y in U,G y ∂μ)≤∫ y,G y ∂μ := by
      refine setIntegral_le_integral gI (Eventually.of_forall fun y=> ?_)
      exact mul_nonneg (div_nonneg (show (0:ℝ) ≤ 2 by norm_num) cc.le) (mul_nonneg (Pn y) (sq_nonneg _))
    calc
      _ ≤ _ := qmin.trans m
      _ = (∫ y in U,F y ∂μ)+(∫ y in U,G y ∂μ) :=
        integral_add fI.integrableOn gI.integrableOn
      _ ≤ (∫ y,F y ∂μ)+(∫ y,G y ∂μ) := add_le_add fb gb
      _ = _ := by unfold F G; rw [integral_const_mul,integral_const_mul]
  have lim : Tendsto (fun j => 2*(∫ y,(q j y-q₀ y)^2 ∂μ)+(2/c)*(∫ y,P y*(q j y)^2 ∂μ))
      atTop (𝓝 0) := by
    simpa using ((err.const_mul 2).add (defect.const_mul (2/c)))
  exact (not_le_of_gt (mul_pos (sq_pos_of_pos ac) vol))
    (ge_of_tendsto lim (Eventually.of_forall key))

#print axioms defect_zero_from_strong_amplitude

end
end EMClassification.Tod3.SpinRigidity
