import TOD6_OTHER_END_ACTUAL_NATIVE_ADAPTED_MATRIX_SAME_NULLS_AND_LIP_R6
import TOD6_OTHER_END_ACTUAL_NATIVE_FORM_AND_STAR_OPPOSITE_NULL_ROWS_R4

open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section
set_option maxHeartbeats 1150000

/-- Produce the same native F and star-F contractions directly from
the physical tangent-plane split. The temporary matrix has first two
columns exactly the two normalized native nulls. -/
theorem other_end_actual_physical_same_lip_split_produces_both_native_eigenrows
    {V Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    (E : (Ix4 → ℝ) ≃ₗ[ℝ] V) (S : (Fin 2 → ℝ) ≃ₗ[ℝ] Y)
    (H A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSym : ∀ a b, H a b = H b a) (hAlt : ∀ a b, A a b = -A b a)
    (k l : V) (u v : Ix4 → ℝ) (hu : E u = k) (hv : E v = l)
    (P : Y →ₗ[ℝ] V) (L : ((ℝ × ℝ) × Y) ≃ₗ[ℝ] V)
    (hL : ∀ (a b : ℝ) (y : Y), L ((a,b),y) = a • k+b • l+P y)
    (hk : H k k = 0) (hl : H l l = 0) (hkl : H k l ≠ 0)
    (hCross : ∀ y, H k (P y) = 0 ∧ H l (P y) = 0)
    (hCrossA : ∀ y, A k (P y) = 0 ∧ A l (P y) = 0)
    (G F : FourMatrix) (s : ℝ) (hS : s=1 ∨ s= -1) (hDet : G.det < 0)
    (hRead : ∀ (J : FourMatrix) i j,
      (J.transpose*G*J) i j = H (E fun a => J a i) (E fun a => J a j) ∧
      (J.transpose*F*J) i j = A (E fun a => J a i) (E fun a => J a j)) :
    let D := physicalPointDual G F s
    ∃ a b : ℝ,
      (∀ j, ∑ i, u i*F i j = a*(∑ i, u i*G i j)) ∧
      (∀ j, ∑ i, v i*F i j = (-a)*(∑ i, v i*G i j)) ∧
      (∀ j, ∑ i, u i*D i j = b*(∑ i, u i*G i j)) ∧
      (∀ j, ∑ i, v i*D i j = (-b)*(∑ i, v i*G i j)) := by
  intro D
  obtain ⟨J,hJ,hJ₀,hJ₁,hRest⟩ :=
    other_end_actual_native_adapted_matrix_keeps_two_null_columns_and_same_screen E S k l P L hL
  let col := fun i : Ix4 => E (fun a => J a i)
  have hkC : col 0 = k := hJ₀
  have hlC : col 1 = l := hJ₁
  have lo (i : Ix4) (hi : i.val < 2) : col i = k ∨ col i = l := by
    fin_cases i
    · exact Or.inl hkC
    · exact Or.inr hlC
    · exact False.elim ((by decide : ¬ (2:ℕ) < 2) hi)
    · exact False.elim ((by decide : ¬ (3:ℕ) < 2) hi)
  have hi (i : Ix4) (hi : 2 ≤ i.val) : ∃ y, col i = P y := by
    fin_cases i
    · exact False.elim ((by decide : ¬ (2:ℕ) ≤ 0) hi)
    · exact False.elim ((by decide : ¬ (2:ℕ) ≤ 1) hi)
    · exact hRest 0
    · exact hRest 1
  have mixed (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : FourMatrix)
      (hR : ∀ i j, R i j = B (col i) (col j))
      (h : ∀ y, B k (P y) = 0 ∧ B l (P y) = 0 ∧
        B (P y) k = 0 ∧ B (P y) l = 0) :
      otherEndNormalScreenBlocks R := by
    intro i j hij
    rw [hR]
    by_cases iLo : i.val < 2
    · have jHi : 2 ≤ j.val := by
        by_contra! he
        have p : otherEndNormalScreenIndex i ↔ otherEndNormalScreenIndex j :=
          ⟨fun _ => he,fun _ => iLo⟩
        rw [hij] at p
        exact p
      obtain ⟨y,hy⟩ := hi j jHi
      rw [hy]
      rcases lo i iLo with a|a
      · rw [a]; exact (h y).1
      · rw [a]; exact (h y).2.1
    · have jLo : j.val < 2 := by
        by_contra he
        have p : otherEndNormalScreenIndex i ↔ otherEndNormalScreenIndex j :=
          ⟨fun a => False.elim (iLo a),fun a => False.elim (he a)⟩
        rw [hij] at p
        exact p
      obtain ⟨y,hy⟩ := hi i (not_lt.mp iLo)
      rw [hy]
      rcases lo j jLo with a|a
      · rw [a]; exact (h y).2.2.1
      · rw [a]; exact (h y).2.2.2
  have hGJ := mixed H (J.transpose*G*J) (fun i j => (hRead J i j).1)
    (fun y => ⟨(hCross y).1,(hCross y).2,
      (hSym (P y) k).trans (hCross y).1,(hSym (P y) l).trans (hCross y).2⟩)
  have hFJ := mixed A (J.transpose*F*J) (fun i j => (hRead J i j).2)
    (fun y => ⟨(hCrossA y).1,(hCrossA y).2,
      (hAlt (P y) k).trans (by rw [(hCrossA y).1,neg_zero]),
      (hAlt (P y) l).trans (by rw [(hCrossA y).2,neg_zero])⟩)
  have hFAlt (i j : Ix4) : (J.transpose*F*J) i j = -(J.transpose*F*J) j i := by
    rw [(hRead J i j).2,(hRead J j i).2,hAlt]
  have h00 : (J.transpose*G*J) 0 0 = 0 := by rw [(hRead J 0 0).1,hJ₀]; exact hk
  have h11 : (J.transpose*G*J) 1 1 = 0 := by rw [(hRead J 1 1).1,hJ₁]; exact hl
  have h01 : (J.transpose*G*J) 0 1 ≠ 0 := by rw [(hRead J 0 1).1,hJ₀,hJ₁]; exact hkl
  have h10 : (J.transpose*G*J) 1 0 = (J.transpose*G*J) 0 1 := by
    rw [(hRead J 1 0).1,(hRead J 0 1).1,hSym]
  obtain ⟨a,b,h0,h1,h2,h3⟩ := other_end_actual_same_native_form_and_physical_dual_opposite_null_rows G F J s hS
    hDet hJ hFAlt hGJ hFJ h00 h11 h01 h10
  have hU := E.injective (hJ₀.trans hu.symm)
  have hV := E.injective (hJ₁.trans hv.symm)
  exact ⟨a,b,fun j => by simpa only [←hU] using h0 j,
    fun j => by simpa only [←hV] using h1 j,
    fun j => by simpa only [←hU] using h2 j,
    fun j => by simpa only [←hV] using h3 j⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_physical_same_lip_split_produces_both_native_eigenrows