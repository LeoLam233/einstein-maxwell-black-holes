import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace EMClassification
open Set Filter
open scoped Topology

/-- Actual gap continuity rules out a first exit if every interior
prefix of a ray gives a positive lower margin at its endpoint. -/
theorem original_wedge_positive_first_exit
    (f : ℝ→ℝ) (L ε : ℝ) (hε : 0<ε) (hc : Continuous f) (h0 : 0<f 0)
    (paid : ∀t∈Icc (0:ℝ) L,(∀s∈Icc (0:ℝ) t,0<f s)→ε≤f t) :
    ∀t∈Icc (0:ℝ) L,0<f t := by
  intro t ht
  by_contra! hneg
  let B := Icc (0:ℝ) L∩{u|f u≤0}
  have cB : IsCompact B := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨t₁,h₁,min₁⟩ := cB.exists_isMinOn
    (show B.Nonempty from ⟨t,ht,hneg⟩) continuous_id.continuousOn
  have ht₁ : t₁∈Icc (0:ℝ) L := h₁.1
  have neg₁ : f t₁≤0 := h₁.2
  have pos₁ : 0<t₁ := by
    by_contra! h
    have e := h.antisymm ht₁.1
    rw [e] at neg₁
    exact h0.not_ge neg₁
  have hleft : Ioo (0:ℝ) t₁⊆{s|ε≤f s} := by
    intro s hs
    have hS : s∈Icc (0:ℝ) L := ⟨hs.1.le,hs.2.le.trans ht₁.2⟩
    apply paid s hS
    intro r hr
    by_contra! neg
    have hr' : r∈B := ⟨⟨hr.1,hr.2.trans hS.2⟩,neg⟩
    have M : t₁≤r := min₁ hr'
    exact (not_le_of_gt (hr.2.trans_lt hs.2)) M
  have hclosed : IsClosed {s|ε≤f s} := isClosed_le continuous_const hc
  have cl : t₁ ∈ closure (Ioo (0:ℝ) t₁) := by
    rw [closure_Ioo pos₁.ne]
    exact ⟨ht₁.1,le_rfl⟩
  have hp : ε≤f t₁ := (closure_minimal hleft hclosed) cl
  exact (hε.trans_le hp).not_ge neg₁

theorem original_wedge_forward_cone_price (d P g κ C t : ℝ)
    (hd : 0<d) (hP : d≤P) (hk : 0<κ) (hC : 0≤C) (ht : 0≤t)
    (hdir : κ*P≤g) (hsmall : 4*C*t≤κ) :
    d≤d+t*g-C*(d+P)*t^2 := by
  have hP0 : 0≤P := hd.le.trans hP
  have h₂ : C*(d+P)*t^2≤C*(2*P)*t^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hP]) hC) (sq_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hP0 ht)
  have h₄ := mul_le_mul_of_nonneg_left hdir ht
  nlinarith only [h₂,h₃,h₄,mul_nonneg (mul_nonneg hk.le hP0) ht]

theorem original_wedge_radial_ball_price (d P g C t : ℝ)
    (hd : 0<d) (hP : P≤d) (hC : 0≤C) (ht : 0≤t) (hdir : -P≤g)
    (hsmall₁ : t≤1/4) (hsmall₂ : 8*C*t^2≤1) :
    d/2≤d+t*g-C*(d+P)*t^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hdir ht
  have h₂ := mul_le_mul_of_nonneg_right hP ht
  have h₃ := mul_le_mul_of_nonneg_right hsmall₁ hd.le
  have h₄ : C*(d+P)*t^2≤C*(2*d)*t^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hP]) hC) (sq_nonneg t)
  have h₅ := mul_le_mul_of_nonneg_right hsmall₂ hd.le
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

end EMClassification
#print axioms EMClassification.original_wedge_positive_first_exit
#print axioms EMClassification.original_wedge_forward_cone_price
#print axioms EMClassification.original_wedge_radial_ball_price
