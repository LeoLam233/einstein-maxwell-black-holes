import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-! C30R L1057–59. A polygonal path within one and the same
original upper wedge. The middle segment goes above the
Lipschitz edge, and the length is controlled independently
of either endpoint's distance to that edge. -/
namespace EMClassification
open Set
noncomputable section
set_option maxRecDepth 3950
set_option maxHeartbeats 1650000

def originalWedgeEpigraph {E : Type*} (a : E→ℝ) (S : Set E) (H : ℝ) : Set (E×ℝ) :=
  {p | p.1∈S ∧ a p.1<p.2 ∧ p.2<H}

theorem original_wedge_actual_epigraph_polygon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E→ℝ) (S : Set E) (cs : Convex ℝ S) (H C : ℝ) (hC : 0≤C)
    (lip : ∀u∈S,∀v∈S,|a u-a v|≤C*‖u-v‖)
    (x y : E×ℝ) (hx : x∈originalWedgeEpigraph a S H)
    (hy : y∈originalWedgeEpigraph a S H)
    (buffer : max x.2 y.2+C*‖y.1-x.1‖<H) :
    ∃p q:E×ℝ,segment ℝ x p⊆originalWedgeEpigraph a S H ∧
      segment ℝ p q⊆originalWedgeEpigraph a S H ∧
      segment ℝ q y⊆originalWedgeEpigraph a S H ∧
      ‖x-p‖+‖p-q‖+‖q-y‖≤(2*C+2)*‖x-y‖ := by
  let d := ‖y.1-x.1‖
  let K := max x.2 y.2+C*d
  let p : E×ℝ := (x.1,K)
  let q : E×ℝ := (y.1,K)
  have z : 0≤C*d := mul_nonneg hC (norm_nonneg _)
  have X : x.2≤K := (le_max_left _ _).trans (le_add_of_nonneg_right z)
  have Y : y.2≤K := (le_max_right _ _).trans (le_add_of_nonneg_right z)
  have low (α β s t : ℝ) (A : 0≤α) (B : 0≤β) (S : α+β=1)
      (q : s≤t) : s≤α*s+β*t := by
    have J := mul_le_mul_of_nonneg_left q B
    nlinarith only [J,congrArg (fun w:ℝ=>w*s) S]
  have up (α β s t : ℝ) (A : 0≤α) (B : 0≤β) (S : α+β=1)
      (q : s≤t) : α*s+β*t≤t := by
    have J := mul_le_mul_of_nonneg_left q A
    nlinarith only [J,congrArg (fun w:ℝ=>w*t) S]
  refine ⟨p,q,?_,?_,?_,?_⟩
  · rintro e ⟨α,β,hα,hβ,h,he⟩
    subst e
    have read : α • x+β • p=(x.1,α*x.2+β*K) := by
      apply Prod.ext
      · change α • x.1+β • x.1=x.1
        rw [←add_smul,h,one_smul]
      · rfl
    rw [read]
    exact ⟨hx.1,hx.2.1.trans_le (low α β _ _ hα hβ h X),
      (up α β _ _ hα hβ h X).trans_lt buffer⟩
  · rintro e ⟨α,β,hα,hβ,h,he⟩
    subst e
    let u := α • x.1+β • y.1
    have read : α • p+β • q=(u,K) := by
      apply Prod.ext
      · rfl
      · change α*K+β*K=K
        rw [←add_mul,h,one_mul]
    have U : u∈S := cs hx.1 hy.1 hα hβ h
    have H₁ : u-x.1=β • (y.1-x.1) := by
      unfold u
      rw [smul_sub]
      have E : x.1=(α+β) • x.1 := by rw [h,one_smul]
      conv_lhs => rhs;rw [E,add_smul]
      abel
    have β₁ : β≤1 := by linarith only [h,hα]
    have stretch : ‖u-x.1‖≤d := by
      rw [H₁,norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_right β₁ (norm_nonneg _)).trans_eq (one_mul _)
    have edge := (le_abs_self (a u-a x.1)).trans (lip u U x.1 hx.1)
    have q := edge.trans (mul_le_mul_of_nonneg_left stretch hC)
    rw [read]
    refine ⟨U,?_,buffer⟩
    change a u<K
    have B := le_max_left x.2 y.2
    dsimp [K]
    linarith only [q,hx.2.1,B]
  · rintro e ⟨α,β,hα,hβ,h,he⟩
    subst e
    have read : α • q+β • y=(y.1,β*y.2+α*K) := by
      apply Prod.ext
      · change α • y.1+β • y.1=y.1
        rw [←add_smul,h,one_smul]
      · change α*K+β*y.2=_
        ring
    rw [read]
    have j := add_comm α β
    rw [h] at j
    exact ⟨hy.1,hy.2.1.trans_le (low β α _ _ hβ hα j.symm Y),
      (up β α _ _ hβ hα j.symm Y).trans_lt buffer⟩
  · have px : ‖x-p‖=K-x.2 := by
      rw [Prod.norm_def]
      change max ‖x.1-x.1‖ ‖x.2-K‖=_
      rw [sub_self,norm_zero,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr X),neg_sub,max_eq_right]
      linarith only [X]
    have qy : ‖q-y‖=K-y.2 := by
      rw [Prod.norm_def]
      change max ‖y.1-y.1‖ ‖K-y.2‖=_
      rw [sub_self,norm_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr Y),max_eq_right]
      linarith only [Y]
    have pq : ‖p-q‖=d := by
      rw [Prod.norm_def]
      change max ‖x.1-y.1‖ ‖K-K‖=_
      rw [sub_self,norm_zero,max_eq_left (norm_nonneg _),norm_sub_rev]
    rw [px,qy,pq]
    have e : 2*(max x.2 y.2)-x.2-y.2=|x.2-y.2| := by
      rcases le_total x.2 y.2 with w|w
      · rw [max_eq_right w,abs_of_nonpos (sub_nonpos.mpr w)]
        ring
      · rw [max_eq_left w,abs_of_nonneg (sub_nonneg.mpr w)]
        ring
    have d₀ : d≤‖x-y‖ := by
      change ‖y.1-x.1‖≤_
      rw [norm_sub_rev,Prod.norm_def]
      exact le_max_left _ _
    have d₁ : |x.2-y.2|≤‖x-y‖ := by
      rw [←Real.norm_eq_abs,Prod.norm_def]
      exact le_max_right _ _
    have R := mul_le_mul_of_nonneg_left d₀ (by linarith only [hC] : 0≤2*C+1)
    dsimp only [K]
    nlinarith only [e,d₁,R]

end
end EMClassification
#print axioms EMClassification.original_wedge_actual_epigraph_polygon

