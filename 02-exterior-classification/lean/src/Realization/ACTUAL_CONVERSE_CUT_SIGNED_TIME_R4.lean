import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

import Mathlib.Analysis.Calculus.MeanValue

/-! C30R §9.3, the original converse cut. Integrate the
cut-off *derivative* rather than multiplying the singular
primitive by the cut-off. On the root plateau, one actual
level then has a finite affine expression in the signed
collar time, giving the prescribed sphere at the root. -/
namespace EMClassification.ConverseCut
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualOuterNormalizedRadialCorrection (χ q:ℝ→ℝ) (R r:ℝ) : ℝ :=
  ∫s in R..r,χ s*q s

theorem original_cut_actual_radial_primitive_derivative
    (χ q:ℝ→ℝ) (b R r:ℝ) (hR:b<R) (hr:b<r)
    (hc:ContinuousOn (fun s=>χ s*q s) (Ioi b)) :
    HasDerivAt (actualOuterNormalizedRadialCorrection χ q R) (χ r*q r) r := by
  have u : uIcc R r⊆Ioi b := fun s hs=>(lt_min_iff.mpr ⟨hR,hr⟩).trans_le hs.1
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono u).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (Ioi_mem_nhds hr))

theorem original_cut_plateau_has_exact_finite_signed_clock
    (χ q G:ℝ→ℝ) (b R ρ C τ₀:ℝ) (hR:b<R) (r0:0<ρ)
    (hc:ContinuousOn (fun s=>χ s*q s) (Ioi b))
    (plateau:∀r∈Ioo b (b+ρ),χ r=1)
    (clock:∀r∈Ioo b (b+ρ),HasDerivAt G (q r+C) r) :
    ∃c:ℝ,∀r∈Ioo b (b+ρ),∀τ:ℝ,
      τ+actualOuterNormalizedRadialCorrection χ q R r=τ₀ →
      τ+G r=c+C*(r-b) := by
  let P := actualOuterNormalizedRadialCorrection χ q R
  let J := fun r:ℝ=>G r-P r-C*(r-b)
  let r₀ := b+ρ/2
  have inside : r₀∈Ioo b (b+ρ) := by
    unfold r₀
    exact ⟨by linarith only [r0],by linarith only [r0]⟩
  have j (r:ℝ) (hr:r∈Ioo b (b+ρ)) : HasDerivAt J 0 r := by
    have p := original_cut_actual_radial_primitive_derivative χ q b R r hR hr.1 hc
    rw [plateau r hr,one_mul] at p
    have c := ((hasDerivAt_id r).sub_const b).const_mul C
    have h := ((clock r hr).sub p).sub c
    have h' : HasDerivAt J ((q r+C)-q r-C*1) r := h
    rw [mul_one,add_sub_cancel_left,sub_self] at h'
    exact h'
  have const (r:ℝ) (hr:r∈Ioo b (b+ρ)) : J r=J r₀ := by
    have v := Convex.norm_image_sub_le_of_norm_deriv_le (f:=J) (C:=0)
      (fun s hs=>(j s hs).differentiableAt) (fun s hs=>by rw [(j s hs).deriv,norm_zero])
      (convex_Ioo b (b+ρ)) inside hr
    rw [zero_mul] at v
    exact sub_eq_zero.mp (norm_le_zero_iff.mp v)
  refine ⟨τ₀+J r₀,?_⟩
  intro r hr τ eq
  have e : G r-P r-C*(r-b)=J r₀ := const r hr
  change τ+P r=τ₀ at eq
  linarith only [e,eq]

end
end EMClassification.ConverseCut
#print axioms EMClassification.ConverseCut.original_cut_actual_radial_primitive_derivative
#print axioms EMClassification.ConverseCut.original_cut_plateau_has_exact_finite_signed_clock
