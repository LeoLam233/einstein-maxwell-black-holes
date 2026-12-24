import TOD6_OTHER_END_ACTUAL_SCREEN_PRESERVING_SKEW_TWO_NULL_LINES_R3
import Mathlib.Tactic.FieldSimp
namespace EMClassification
noncomputable section
variable {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]

/-- Direct-sum coordinates for the *actual* orthogonal screen and the
two original null lines. Normal coefficients are the two original
metric contractions; no positive orthonormal frame is selected. -/
theorem other_end_actual_has_null_pair_and_same_screen_linear_equiv
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ u v, B u v = B v u)
    (k l : V) (hk : B k k = 0) (hl : B l l = 0) (hkl : B k l ≠ 0)
    (J : Y →ₗ[ℝ] V) (hJ : Function.Injective J)
    (hK : ∀ y, B k (J y) = 0) (hL : ∀ y, B l (J y) = 0)
    (hR : ∀ w, B k w = 0 → B l w = 0 → ∃ y, J y = w) :
    ∃ A : ((ℝ × ℝ) × Y) ≃ₗ[ℝ] V,
      ∀ (a b : ℝ) (y : Y), A ((a,b),y) = a • k+b • l+J y := by
  let F : ((ℝ × ℝ) × Y) →ₗ[ℝ] V :=
    { toFun := fun j => j.1.1 • k+j.1.2 • l+J j.2
      map_add' := by intro a b; simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]; abel
      map_smul' := by
        rintro c ⟨⟨a,b⟩,y⟩
        change (c*a) • k+(c*b) • l+J (c • y) = c • (a • k+b • l+J y)
        rw [map_smul,smul_add,smul_add,smul_smul,smul_smul] }
  have readK (a b : ℝ) (y : Y) : B k (F ((a,b),y)) = b*B k l := by
    change B k (a • k+b • l+J y) = _
    simp only [map_add,map_smul,smul_eq_mul,hk,hK,mul_zero,zero_add,add_zero]
  have readL (a b : ℝ) (y : Y) : B l (F ((a,b),y)) = a*B k l := by
    change B l (a • k+b • l+J y) = _
    simp only [map_add,map_smul,smul_eq_mul,hl,hL,mul_zero,add_zero,hSym l k]
  have hInj : Function.Injective F := by
    rintro ⟨⟨a,b⟩,y⟩ ⟨⟨c,d⟩,z⟩ h
    have h1 := congrArg (B k) h
    have h2 := congrArg (B l) h
    rw [readK,readK] at h1
    rw [readL,readL] at h2
    have hac := mul_right_cancel₀ hkl h2
    have hbd := mul_right_cancel₀ hkl h1
    subst c
    subst d
    have hYZ : J y = J z := by
      change a • k+b • l+J y = a • k+b • l+J z at h
      exact add_left_cancel h
    rw [hJ hYZ]
  have hSurj : Function.Surjective F := by
    intro x
    let a := B l x / B k l
    let b := B k x / B k l
    let w := x-a • k-b • l
    have hwK : B k w = 0 := by
      change B k (x-a • k-b • l)=0
      simp only [map_sub,map_smul,smul_eq_mul,hk,mul_zero,sub_zero,b,div_mul_cancel₀ _ hkl,sub_self]
    have hwL : B l w = 0 := by
      change B l (x-a • k-b • l)=0
      simp only [map_sub,map_smul,smul_eq_mul,hl,hSym l k,mul_zero,a,div_mul_cancel₀ _ hkl,sub_self]
    obtain ⟨y,hy⟩ := hR w hwK hwL
    refine ⟨((a,b),y),?_⟩
    change a • k+b • l+J y=x
    rw [hy]
    dsimp only [w]
    abel
  exact ⟨LinearEquiv.ofBijective F ⟨hInj,hSurj⟩,fun _ _ _ => rfl⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_has_null_pair_and_same_screen_linear_equiv