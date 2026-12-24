import TOD4_MAXIMAL_ACTUAL_FROZEN_COLLAR_RADIAL_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Sqrt

/-! The physical graph flux uses P⁻¹ᐟ² on its open spacelike
domain. A fixed pressure margin and upper bound allow one
compactly supported smooth scalar extension with exactly
the same values on the full pressure range. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff
noncomputable section

def actualGraphPressureRootCutoff (d M : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x-d/2)/(d/2))*Real.smoothTransition (M+1-x)

def actualGraphPressureRootExtension (d M : ℝ) (x : ℝ) : ℝ :=
  actualGraphPressureRootCutoff d M x*(Real.sqrt x)⁻¹

theorem actualGraph_pressure_root_on_same_range
    (d M : ℝ) (d₀ : 0<d) :
    ContDiff ℝ ∞ (actualGraphPressureRootExtension d M) ∧
      HasCompactSupport (actualGraphPressureRootExtension d M) ∧
      EqOn (actualGraphPressureRootExtension d M) (fun x=>(Real.sqrt x)⁻¹) (Icc d M) := by
  let χ := actualGraphPressureRootCutoff d M
  let f := actualGraphPressureRootExtension d M
  have hL : ContDiff ℝ ∞ (fun x : ℝ=>(x-d/2)/(d/2)) :=
    (contDiff_id.sub contDiff_const).div_const (d/2)
  have hR : ContDiff ℝ ∞ (fun x : ℝ=>M+1-x) := contDiff_const.sub contDiff_id
  have χC : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp hL).mul (Real.smoothTransition.contDiff.comp hR)
  have zL (x : ℝ) (hx : x≤d/2) : f x=0 := by
    let E := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (half_pos d₀).le
    unfold f actualGraphPressureRootExtension actualGraphPressureRootCutoff
    rw [Real.smoothTransition.zero_of_nonpos E,zero_mul,zero_mul]
  have zR (x : ℝ) (hx : M+1≤x) : f x=0 := by
    unfold f actualGraphPressureRootExtension actualGraphPressureRootCutoff
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),mul_zero,zero_mul]
  have s : tsupport f⊆Icc (d/2) (M+1) := by
    apply closure_minimal _ isClosed_Icc
    intro x h
    by_contra! Q
    have H : d/2≤x := le_of_not_gt (fun z=>h (zL x z.le))
    exact Q ⟨H,le_of_not_gt (fun z=>h (zR x z.le))⟩
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) s,?_⟩
  · intro x
    by_cases h : 0<x
    · have J : ContDiffAt ℝ ∞ (fun y : ℝ=>Real.sqrt y) x := by
        simpa only [Real.sqrt_eq_rpow] using (Real.contDiffAt_rpow_const_of_ne (p:=(1/2:ℝ)) (n:=∞) h.ne')
      have B : ContDiffAt ℝ ∞ (fun y : ℝ=>(Real.sqrt y)⁻¹) x :=
        J.inv (Real.sqrt_pos.mpr h).ne'
      exact χC.contDiffAt.mul B
    · have q : x<d/2 := (le_of_not_gt h).trans_lt (half_pos d₀)
      have O : IsOpen {y : ℝ| y<d/2} := isOpen_lt continuous_id continuous_const
      have hq : x∈{y : ℝ| y<d/2} := q
      have E : f=ᶠ[𝓝 x] fun _=>0 := (O.eventually_mem hq).mono (fun y h=>zL y (show y<d/2 from h).le)
      exact contDiffAt_const.congr_of_eventuallyEq E
  · intro x h
    have L : 1≤(x-d/2)/(d/2) :=
      (le_div_iff₀ (half_pos d₀)).mpr (by linarith only [h.1])
    have R : 1≤M+1-x := by linarith only [h.2]
    unfold actualGraphPressureRootExtension actualGraphPressureRootCutoff
    rw [Real.smoothTransition.one_of_one_le L,Real.smoothTransition.one_of_one_le R,one_mul,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_pressure_root_on_same_range
