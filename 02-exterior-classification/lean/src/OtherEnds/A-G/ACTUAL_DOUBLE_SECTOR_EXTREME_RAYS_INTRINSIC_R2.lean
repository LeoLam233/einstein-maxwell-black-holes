import TOD6_OTHER_END_ACTUAL_DOUBLE_SECTOR_DUAL_NONNEGATIVE_SPAN

namespace EMClassification
noncomputable section

/-- The two extreme rays of a genuine two-active tangent sector are
intrinsic, up to exchanging the two side labels. This only uses
weak dual positivity and exact two-dimensional coordinate tests. -/
theorem other_end_actual_double_sector_positive_rays_are_intrinsic
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B C D : V →ₗ[ℝ] ℝ) (u w p q : V)
    (hAu : A u = 1) (hBu : B u = 0) (hAw : A w = 0) (hBw : B w = 1)
    (hCp : C p = 1) (hDp : D p = 0) (hCq : C q = 0) (hDq : D q = 1)
    (h1 : ∀ x, 0 < A x → 0 < B x → 0 ≤ C x ∧ 0 ≤ D x)
    (h2 : ∀ x, 0 < C x → 0 < D x → 0 ≤ A x ∧ 0 ≤ B x) :
    (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ (∀ x, C x = c*A x) ∧ (∀ x, D x = d*B x)) ∨
    (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ (∀ x, C x = c*B x) ∧ (∀ x, D x = d*A x)) := by
  obtain ⟨a,b,ha,hb,hC⟩ :=
    other_end_actual_double_sector_positive_dual_is_nonnegative_span A B C u w hAu hBu hAw hBw
      (fun x hx hy => (h1 x hx hy).1)
  obtain ⟨c,d,hc,hd,hD⟩ :=
    other_end_actual_double_sector_positive_dual_is_nonnegative_span A B D u w hAu hBu hAw hBw
      (fun x hx hy => (h1 x hx hy).2)
  obtain ⟨e,f,he,hf,hA⟩ :=
    other_end_actual_double_sector_positive_dual_is_nonnegative_span C D A p q hCp hDp hCq hDq
      (fun x hx hy => (h2 x hx hy).1)
  obtain ⟨g,i,hg,hi,hB⟩ :=
    other_end_actual_double_sector_positive_dual_is_nonnegative_span C D B p q hCp hDp hCq hDq
      (fun x hx hy => (h2 x hx hy).2)
  have hCu : C u = a := by rw [hC,hAu,hBu,mul_one,mul_zero,add_zero]
  have hCw : C w = b := by rw [hC,hAw,hBw,mul_zero,mul_one,zero_add]
  have hDu : D u = c := by rw [hD,hAu,hBu,mul_one,mul_zero,add_zero]
  have hDw : D w = d := by rw [hD,hAw,hBw,mul_zero,mul_one,zero_add]
  have aa := hA u
  rw [hAu,hCu,hDu] at aa
  have ab := hA w
  rw [hAw,hCw,hDw] at ab
  have ba := hB u
  rw [hBu,hCu,hDu] at ba
  have bb := hB w
  rw [hBw,hCw,hDw] at bb
  rcases lt_or_eq_of_le he with he'|he'
  · have hbez : b = 0 := (mul_eq_zero.mp (show e*b = 0 by nlinarith only [ab,mul_nonneg he hb,mul_nonneg hf hd])).resolve_left he'.ne'
    rw [hbez,mul_zero,zero_add] at bb
    have hdz : 0 < d := by
      have hn : i*d ≠ 0 := by rw [←bb]; exact one_ne_zero
      exact lt_of_le_of_ne hd (Ne.symm (fun hz => hn (by rw [hz,mul_zero])))
    have hiz : 0 < i := by
      have hn : i*d ≠ 0 := by rw [←bb]; exact one_ne_zero
      exact lt_of_le_of_ne hi (Ne.symm (fun hz => hn (by rw [hz,zero_mul])))
    have hcez : c = 0 := (mul_eq_zero.mp (show i*c = 0 by nlinarith only [ba,mul_nonneg hg ha,mul_nonneg hi hc])).resolve_left hiz.ne'
    rw [hcez,mul_zero,add_zero] at aa
    have haz : 0 < a := by
      have hn : e*a ≠ 0 := by rw [←aa]; exact one_ne_zero
      exact lt_of_le_of_ne ha (Ne.symm (fun hz => hn (by rw [hz,mul_zero])))
    exact Or.inl ⟨a,d,haz,hdz,fun x => by rw [hC,hbez,zero_mul,add_zero],
      fun x => by rw [hD,hcez,zero_mul,zero_add]⟩
  · have hez : e = 0 := he'.symm
    rw [hez,zero_mul,zero_add] at aa ab
    have hfz : 0 < f := by
      have hn : f*c ≠ 0 := by rw [←aa]; exact one_ne_zero
      exact lt_of_le_of_ne hf (Ne.symm (fun hz => hn (by rw [hz,zero_mul])))
    have hcz : 0 < c := by
      have hn : f*c ≠ 0 := by rw [←aa]; exact one_ne_zero
      exact lt_of_le_of_ne hc (Ne.symm (fun hz => hn (by rw [hz,mul_zero])))
    have hdez : d = 0 := (mul_eq_zero.mp ab.symm).resolve_left hfz.ne'
    rw [hdez,mul_zero,add_zero] at bb
    have hgz : 0 < g := by
      have hn : g*b ≠ 0 := by rw [←bb]; exact one_ne_zero
      exact lt_of_le_of_ne hg (Ne.symm (fun hz => hn (by rw [hz,zero_mul])))
    have hbz : 0 < b := by
      have hn : g*b ≠ 0 := by rw [←bb]; exact one_ne_zero
      exact lt_of_le_of_ne hb (Ne.symm (fun hz => hn (by rw [hz,mul_zero])))
    have haez : a = 0 := (mul_eq_zero.mp (show g*a = 0 by nlinarith only [ba,mul_nonneg hg ha,mul_nonneg hi hc])).resolve_left hgz.ne'
    exact Or.inr ⟨b,c,hbz,hcz,fun x => by rw [hC,haez,zero_mul,zero_add],
      fun x => by rw [hD,hdez,zero_mul,add_zero]⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_double_sector_positive_rays_are_intrinsic