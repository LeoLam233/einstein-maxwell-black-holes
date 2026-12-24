import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

/-- The same second temporal clock supplies a *uniform* strictly
positive height clearance at both compact artificial rims. A
smoother within that common clearance leaves the opposite signs
unchanged, independent of any regularity of the rim. -/
theorem actualS1_true_compact_rim_signs_survive_the_actual_sinh_height_move_and_uniform_smoothing
    {X : Type*} [TopologicalSpace X] (P F : Set X)
    (Pc : IsCompact P) (Fc : IsCompact F) (τ s lo hi : X→ℝ)
    (τP : ContinuousOn τ P) (τF : ContinuousOn τ F)
    (Pneg : ∀ x∈P,τ x<0) (Fpos : ∀ x∈F,0<τ x)
    (Ph : ∀ x∈P,s x=hi x) (Fh : ∀ x∈F,s x=lo x)
    (a ε : ℝ) (a0 : 0<a) (ε0 : 0<ε) :
    ∃ δ > 0, ∀ w : X→ℝ,
      (∀ x∈P∪F, |w x-(s x-ε*Real.sinh (a*τ x))|≤δ) →
      (∀ x∈P,hi x+δ≤w x)∧(∀ x∈F,w x+δ≤lo x) := by
  obtain ⟨mP,mP0,PP⟩ := Pc.exists_forall_le' τP.neg (fun x X=>neg_pos.mpr (Pneg x X))
  obtain ⟨mF,mF0,FF⟩ := Fc.exists_forall_le' τF Fpos
  let m := min mP mF
  have m0 : 0<m := lt_min mP0 mF0
  let δ := ε*Real.sinh (a*m)/2
  have δ0 : 0<δ := by dsimp only [δ]; exact half_pos (mul_pos ε0 (Real.sinh_pos_iff.mpr (mul_pos a0 m0)))
  refine ⟨δ,δ0,?_⟩
  intro w E
  constructor
  · intro x X
    have T : m≤-τ x := (min_le_left _ _).trans (PP x X)
    have P : Real.sinh (a*τ x)≤ -(Real.sinh (a*m)) := by
      have D : a*τ x≤ -(a*m) := by nlinarith only [mul_le_mul_of_nonneg_left T a0.le]
      simpa only [Real.sinh_neg] using Real.sinh_le_sinh.mpr D
    have D := mul_le_mul_of_nonneg_left P ε0.le
    have V := (abs_le.mp (E x (Or.inl X))).1
    rw [Ph x X] at V
    dsimp only [δ] at V ⊢
    linarith only [V,D]
  · intro x X
    have T : m≤τ x := (min_le_right _ _).trans (FF x X)
    have P := Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left T a0.le)
    have D := mul_le_mul_of_nonneg_left P ε0.le
    have V := (abs_le.mp (E x (Or.inr X))).2
    rw [Fh x X] at V
    dsimp only [δ] at V ⊢
    linarith only [V,D]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_compact_rim_signs_survive_the_actual_sinh_height_move_and_uniform_smoothing
