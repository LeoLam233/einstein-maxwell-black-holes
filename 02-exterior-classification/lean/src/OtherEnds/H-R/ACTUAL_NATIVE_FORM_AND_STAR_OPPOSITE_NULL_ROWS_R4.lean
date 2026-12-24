import TOD6_OTHER_END_ACTUAL_HODGE_AND_FORM_NULL_ROWS_ON_SAME_SPLIT_R4
import TOD6_OTHER_END_ACTUAL_SAME_ADAPTED_ROW_RETURNS_NATIVE_CONTRACTION

open scoped Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section
set_option maxHeartbeats 1300000

/-- The two physical lowered forms, in the same native metric and
orientation, both have opposite contractions down the two normal null
columns. The adapted frame is only auxiliary and need not be bounded
as the two normals coalesce. -/
theorem other_end_actual_same_native_form_and_physical_dual_opposite_null_rows
    (G F J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hG : G.det < 0) (hJ : IsUnit J.det)
    (hF : ∀ i j, (J.transpose*F*J) i j = -(J.transpose*F*J) j i)
    (hGB : otherEndNormalScreenBlocks (J.transpose*G*J))
    (hFB : otherEndNormalScreenBlocks (J.transpose*F*J))
    (h00 : (J.transpose*G*J) 0 0 = 0) (h11 : (J.transpose*G*J) 1 1 = 0)
    (h01 : (J.transpose*G*J) 0 1 ≠ 0)
    (h10 : (J.transpose*G*J) 1 0 = (J.transpose*G*J) 0 1) :
    let D := physicalPointDual G F s
    ∃ a b : ℝ,
      (∀ j, ∑ i, J i 0*F i j = a*(∑ i, J i 0*G i j)) ∧
      (∀ j, ∑ i, J i 1*F i j = (-a)*(∑ i, J i 1*G i j)) ∧
      (∀ j, ∑ i, J i 0*D i j = b*(∑ i, J i 0*G i j)) ∧
      (∀ j, ∑ i, J i 1*D i j = (-b)*(∑ i, J i 1*G i j)) := by
  intro D
  let G' := J.transpose*G*J
  let F' := J.transpose*F*J
  have hJ0 : J.det ≠ 0 := (isUnit_iff_ne_zero.mp hJ)
  have hG' : G'.det < 0 := by
    rw [show G'.det = J.det^2 * G.det from by
      simp only [G',Matrix.det_mul,Matrix.det_transpose]; ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hJ0) hG
  obtain ⟨t,ht,hOr⟩ : ∃ t : ℝ, (t=1 ∨ t= -1) ∧ 0 < t*s*J.det := by
    have hss : s*s=1 := by rcases hs with rfl|rfl <;> norm_num
    rcases lt_or_gt_of_ne hJ0 with hn|hp
    · refine ⟨-s,?_,?_⟩
      · rcases hs with rfl|rfl <;> norm_num
      · rw [neg_mul,hss,neg_mul,one_mul]
        exact neg_pos.mpr hn
    · exact ⟨s,hs,by simpa only [hss,one_mul] using hp⟩
  have hDual : physicalPointDual G' F' t = J.transpose*D*J :=
    physicalPointDual_covariant G G' F F' J t s ht hs hG hG' rfl rfl hOr
  have hF00 : F' 0 0 = 0 := by linarith only [hF 0 0]
  have hF11 : F' 1 1 = 0 := by linarith only [hF 1 1]
  obtain ⟨a,ha0,ha1⟩ :=
    other_end_actual_same_split_form_two_null_rows G' F' hGB hFB h00 h11 h01 h10 hF00 hF11 (hF 1 0)
  obtain ⟨b,hb0,hb1⟩ :=
    other_end_actual_original_hodge_same_split_two_null_rows G' F' t (isUnit_iff_ne_zero.mpr hG'.ne)
      hGB hFB h00 h11 h01 h10
  rw [hDual] at hb0 hb1
  exact ⟨a,b,
    other_end_actual_pullback_row_relation_returns_native_contractions G F J hJ 0 a ha0,
    other_end_actual_pullback_row_relation_returns_native_contractions G F J hJ 1 (-a) ha1,
    other_end_actual_pullback_row_relation_returns_native_contractions G D J hJ 0 b hb0,
    other_end_actual_pullback_row_relation_returns_native_contractions G D J hJ 1 (-b) hb1⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.other_end_actual_same_native_form_and_physical_dual_opposite_null_rows