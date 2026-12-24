import TOD2_REALIZATION_ACTUAL_ORIGINAL_CAUSAL_CLOCK_WORD_PRODUCTION_R4

/-! Radial/logarithmic or inverse-distance slab bounds hold on the
actual finite causal word, not only on a single model arc. The same
physical clock telescopes without accumulating one cost per join. -/
namespace EMClassification
open Set Function
open scoped Manifold
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actual_causal_word_telescopes_same_clock_and_scalar_slab
    (g:MetricField M) (V:(x:M)→TVec x) (D:Set M) (T R:D→ℝ) (K:ℝ)
    (P:∀a b:D,CausalPieceIn g V D a b→
      T a≤T b∧R b-R a≤K*(T b-T a)) :
    ∀x y:D,CausalIn g V D x y→T x≤T y∧R y-R x≤K*(T y-T x) := by
  intro x y h
  change Relation.ReflTransGen (CausalPieceIn g V D) x y at h
  induction h with
  | refl => simp
  | @tail a b _ H ih =>
      obtain ⟨ta,tb⟩:=P a b H
      refine ⟨ih.1.trans ta,?_⟩
      rw [show K*(T b-T x)=K*(T a-T x)+K*(T b-T a) by ring]
      linarith only [ih.2,tb]

theorem actual_causal_diamond_is_in_same_clock_scalar_slab
    {ι:Type*} (g:MetricField M) (V:(x:M)→TVec x) (D:Set M)
    (T:D→ℝ) (R:ι→D→ℝ) (K:ι→ℝ)
    (P:∀i,0≤K i) (DT:∀a b:D,CausalPieceIn g V D a b→T a≤T b)
    (Price:∀i a b,CausalPieceIn g V D a b→
      R i b-R i a≤K i*(T b-T a))
    (x y z:D) (Vx:CausalIn g V D x z) (Vy:CausalIn g V D z y) :
    T z∈Icc (T x) (T y)∧∀i,R i z≤R i x+K i*(T y-T x) := by
  have clock := actual_causal_word_telescopes_same_clock_and_scalar_slab
    g V D T (fun _=>0) 0 (fun a b h=>⟨DT a b h,by simp⟩)
  have a := (clock x z Vx).1
  have b := (clock z y Vy).1
  refine ⟨⟨a,b⟩,fun i=>?_⟩
  have f := actual_causal_word_telescopes_same_clock_and_scalar_slab g V D T (R i) (K i)
    (fun a b h=>⟨DT a b h,Price i a b h⟩) x z Vx
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right b (T x)) (P i)
  linarith only [f.2,h]

end
end EMClassification
#print axioms EMClassification.actual_causal_word_telescopes_same_clock_and_scalar_slab
#print axioms EMClassification.actual_causal_diamond_is_in_same_clock_scalar_slab
