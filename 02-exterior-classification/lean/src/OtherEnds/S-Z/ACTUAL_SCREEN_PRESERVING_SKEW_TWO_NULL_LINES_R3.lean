import TOD6_OTHER_END_ACTUAL_SKEW_TWO_FUTURE_NULL_LINES_INWARD_PAIRING
import Mathlib.Tactic.FieldSimp
namespace EMClassification
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A skew endomorphism preserving the true common spacelike screen
preserves the two normal null lines separately, with opposite
eigenvalues. No choice of spatial frame is needed for the lines. -/
theorem other_end_actual_screen_preserving_skew_has_opposite_null_eigenvalues
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG : ∀ u v, g u v = g v u)
    (A : V →ₗ[ℝ] V) (hA : ∀ u v, g (A u) v = -g u (A v))
    (k l : V) (hk : g k k = 0) (hl : g l l = 0) (hkl : g k l ≠ 0)
    (hPos : ∀ w ≠ 0, g k w = 0 → g l w = 0 → 0 < g w w)
    (hPres : ∀ w, g k w = 0 → g l w = 0 → g k (A w) = 0 ∧ g l (A w) = 0) :
    ∃ μ : ℝ, A k = μ • k ∧ A l = (-μ) • l := by
  let μ := g l (A k) / g k l
  have hkk : g k (A k) = 0 := by linarith only [hA k k,hG (A k) k]
  have hll : g l (A l) = 0 := by linarith only [hA l l,hG (A l) l]
  have hm : μ * g k l = g l (A k) := div_mul_cancel₀ _ hkl
  have hKL : g k (A l) = -g l (A k) := by linarith only [hA k l,hG (A k) l]
  let e := A k - μ • k
  let f := A l - (-μ) • l
  have heK : g k e = 0 := by simp [e,map_sub,map_smul,hkk,hk]
  have heL : g l e = 0 := by
    change g l (A k-μ • k)=0
    rw [map_sub,map_smul,smul_eq_mul,hG l k,hm,sub_self]
  have hfK : g k f = 0 := by
    change g k (A l-(-μ) • l)=0
    rw [map_sub,map_smul,smul_eq_mul,hKL,neg_mul,hm,sub_self]
  have hfL : g l f = 0 := by simp [f,map_smul,hll,hl]
  have hze : e = 0 := by
    by_contra h
    have hh := hPos e h heK heL
    have hPresE := (hPres e heK heL).1
    have hEe : g e e = 0 := by
      change g e (A k-μ • k) = 0
      rw [map_sub,map_smul,smul_eq_mul,hG e (A k),hG e k,hA k e,hPresE,heK]
      ring
    exact (ne_of_gt hh) hEe
  have hzf : f = 0 := by
    by_contra h
    have hh := hPos f h hfK hfL
    have hPresF := (hPres f hfK hfL).2
    have hFf : g f f = 0 := by
      change g f (A l-(-μ) • l) = 0
      rw [map_sub,map_smul,smul_eq_mul,hG f (A l),hG f l,hA l f,hPresF,hfL]
      ring
    exact (ne_of_gt hh) hFf
  exact ⟨μ,sub_eq_zero.mp hze,sub_eq_zero.mp hzf⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_screen_preserving_skew_has_opposite_null_eigenvalues
