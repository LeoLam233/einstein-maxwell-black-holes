import TOD6_OTHER_END_ACTUAL_COALESCING_CORNER_CONORMAL_NONSINGULAR
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- On the two genuine normals spanning the transverse plane, the
same two constraint rows have the native Gram block (up to the
two nonzero defining-function scales). Invertibility works at any
positive gap, no uniform angular separation is required. -/
theorem other_end_coalescing_original_corner_transverse_derivative_invertible
    (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s d c₁ c₂ : ℝ)
    (hd : 0 < d) (hsmall : d < 1) (hs : d^2 = 2-2*s)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (hRead : ∀ a b : ℝ, A (a,b) = (c₁ * (a+b*s), c₂ * (a*s+b))) :
    A.IsInvertible := by
  have hD := (other_end_coalescing_original_corner_conormal_matrix_nonsingular s d hd hsmall hs).2
  have hInj : Injective A := by
    intro a b he
    have hz : A (a-b) = 0 := by rw [map_sub,he,sub_self]
    have hE := hRead (a.1-b.1) (a.2-b.2)
    change A (a-b) = _ at hE
    rw [hz] at hE
    have ha := (mul_eq_zero.mp (congrArg Prod.fst hE).symm).resolve_left h₁
    have hb := (mul_eq_zero.mp (congrArg Prod.snd hE).symm).resolve_left h₂
    obtain ⟨hA,hB⟩ := hD _ _ ha hb
    exact Prod.ext (sub_eq_zero.mp hA) (sub_eq_zero.mp hB)
  have hp := (other_end_coalescing_original_corner_conormal_matrix_nonsingular s d hd hsmall hs).1
  have hSur : Surjective A := by
    intro w
    let u := w.1/c₁
    let v := w.2/c₂
    refine ⟨((u-v*s)/(1-s^2),(v-u*s)/(1-s^2)),?_⟩
    rw [hRead]
    apply Prod.ext
    · change c₁ * ((u-v*s)/(1-s^2)+(v-u*s)/(1-s^2)*s) = w.1
      dsimp [u,v]
      field_simp [h₁,h₂,hp.ne']
      ring
    · change c₂ * ((u-v*s)/(1-s^2)*s+(v-u*s)/(1-s^2)) = w.2
      dsimp [u,v]
      field_simp [h₁,h₂,hp.ne']
      ring
  have hBij : Bijective A.toLinearMap := ⟨hInj,hSur⟩
  let E := (LinearEquiv.ofBijective A.toLinearMap hBij).toContinuousLinearEquiv
  exact ⟨E,rfl⟩

end
end EMClassification
#print axioms EMClassification.other_end_coalescing_original_corner_transverse_derivative_invertible


