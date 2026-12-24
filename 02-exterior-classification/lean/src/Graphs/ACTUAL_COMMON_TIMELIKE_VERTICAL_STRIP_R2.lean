import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! A common physical graph radius does not need a stationary
vertical vector. Monotonicity on genuine timelike verticals and
on a small common tilted cone brackets the same zero of each
defining function. No derivative of the original graph appears
in the size of this common box. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

variable {E : Type*} [PseudoMetricSpace E]

theorem actualGraph_common_vertical_graph_from_tilted_monotonicity
    (F : ℝ→E→ℝ) (x₀ : E) (t₀ R B : ℝ) (L : NNReal)
    (hR : 0<R) (hB : 0<B) (fit : 3*(L:ℝ)*R<B) (anchor : F t₀ x₀=0)
    (c : ∀ x∈ball x₀ R,ContinuousOn (fun t=>F t x) (Icc (t₀-B) (t₀+B)))
    (mono : ∀ x∈ball x₀ R,StrictMonoOn (fun t=>F t x) (Icc (t₀-B) (t₀+B)))
    (tilted : ∀ x∈ball x₀ R,∀ y∈ball x₀ R,∀ t,
      t∈Icc (t₀-B) (t₀+B) →
      t+(L:ℝ)*dist x y∈Icc (t₀-B) (t₀+B) →
      F t x≤F (t+(L:ℝ)*dist x y) y) :
    ∃ w : E→ℝ,LipschitzOnWith L w (ball x₀ R) ∧ w x₀=t₀ ∧
      (∀ x∈ball x₀ R,F (w x) x=0 ∧ |w x-t₀|≤(L:ℝ)*dist x x₀) ∧
      ∀ x∈ball x₀ R,∀ t∈Icc (t₀-B) (t₀+B),F t x=0→t=w x := by
  classical
  let I := Icc (t₀-B) (t₀+B)
  let U := ball x₀ R
  let d := fun x=>(L:ℝ)*dist x x₀
  have xU : x₀∈U := mem_ball_self hR
  have tI : t₀∈I := ⟨by linarith only [hB],by linarith only [hB]⟩
  have d₀ (x : E) : 0≤d x := mul_nonneg L.coe_nonneg dist_nonneg
  have dR (x : E) (hx : x∈U) : d x≤(L:ℝ)*R :=
    mul_le_mul_of_nonneg_left (mem_ball.mp hx).le L.coe_nonneg
  have dB (x : E) (hx : x∈U) : d x<B := by
    have P := mul_nonneg L.coe_nonneg hR.le
    linarith only [dR x hx,fit,P]
  have sol (x : E) (hx : x∈U) : ∃ t∈Icc (t₀-d x) (t₀+d x),F t x=0 := by
    have left : t₀-d x∈I := ⟨by linarith only [dB x hx],by linarith only [d₀ x,hB]⟩
    have right : t₀+d x∈I := ⟨by linarith only [d₀ x,hB],by linarith only [dB x hx]⟩
    have q (y : ℝ) (hy : y∈Icc (t₀-d x) (t₀+d x)) : y∈I :=
      ⟨left.1.trans hy.1,hy.2.trans right.2⟩
    have H₁ := tilted x hx x₀ xU (t₀-d x) left
      (by rwa [show t₀-d x+(L:ℝ)*dist x x₀=t₀ by unfold d; ring])
    have H₂ := tilted x₀ xU x hx t₀ tI (by rwa [dist_comm x₀ x])
    rw [show t₀-d x+(L:ℝ)*dist x x₀=t₀ by unfold d; ring,anchor] at H₁
    rw [anchor,dist_comm x₀ x] at H₂
    exact intermediate_value_Icc (by linarith only [d₀ x]) ((c x hx).mono q) ⟨H₁,H₂⟩
  let w := fun x=>if hx : x∈U then Classical.choose (sol x hx) else t₀
  have hw (x : E) (hx : x∈U) : w x∈Icc (t₀-d x) (t₀+d x) ∧ F (w x) x=0 := by
    exact (by simpa only [w,dite_eq_left hx] using Classical.choose_spec (sol x hx))
  have wI (x : E) (hx : x∈U) : w x∈I := by
    exact ⟨by have := (hw x hx).1.1; linarith only [this,dB x hx],
      by have := (hw x hx).1.2; linarith only [this,dB x hx]⟩
  have uniq (x : E) (hx : x∈U) (t : ℝ) (ht : t∈I) (hz : F t x=0) : t=w x := by
    apply (mono x hx).injOn ht (wI x hx)
    change F t x=F (w x) x
    rw [hz,(hw x hx).2]
  have price (x y : E) (hx : x∈U) (hy : y∈U) : w y≤w x+(L:ℝ)*dist x y := by
    have distxy : dist x y≤2*R := by
      have T := dist_triangle_right x y x₀
      have b₁ := (mem_ball.mp hx).le
      have b₂ := (mem_ball.mp hy).le
      linarith only [T,b₁,b₂]
    have Mp := mul_le_mul_of_nonneg_left distxy L.coe_nonneg
    have M₀ := mul_nonneg L.coe_nonneg (dist_nonneg : 0≤dist x y)
    have htop : w x+(L:ℝ)*dist x y∈I := by
      have Ax := (hw x hx).1
      exact ⟨by have := (wI x hx).1; linarith only [this,M₀],
        by have := Ax.2; nlinarith only [this,dR x hx,Mp,fit]⟩
    have Z := tilted x hx y hy (w x) (wI x hx) htop
    rw [(hw x hx).2] at Z
    by_contra hs
    have K := mono y hy htop (wI y hy) (lt_of_not_ge hs)
    change F (w x+(L:ℝ)*dist x y) y<F (w y) y at K
    rw [(hw y hy).2] at K
    exact (not_lt_of_ge Z) K
  refine ⟨w,LipschitzOnWith.of_dist_le_mul ?_,(uniq x₀ xU t₀ tI anchor).symm,?_,uniq⟩
  · intro x hx y hy
    rw [Real.dist_eq]
    apply abs_le.mpr
    have u := price x y hx hy
    have v := price y x hy hx
    rw [dist_comm y x] at v
    exact ⟨by linarith only [u],by linarith only [v]⟩
  · intro x hx
    refine ⟨(hw x hx).2,abs_le.mpr ?_⟩
    exact ⟨by linarith only [(hw x hx).1.1],by linarith only [(hw x hx).1.2]⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_common_vertical_graph_from_tilted_monotonicity
