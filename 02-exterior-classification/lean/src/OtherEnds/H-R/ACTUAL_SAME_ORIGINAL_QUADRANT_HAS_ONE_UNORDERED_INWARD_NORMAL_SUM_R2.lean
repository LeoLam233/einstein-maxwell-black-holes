import TOD6_OTHER_END_ACTUAL_DOUBLE_SECTOR_EXTREME_RAYS_INTRINSIC_R2
import TOD6_OTHER_END_ACTUAL_SAME_SIGNED_GERMS_FIRST_ORDER_SECTOR_R2
import TOD6_OTHER_END_ACTUAL_SIGNED_PRESSURE_INTRINSIC_POSITIVE_SCALE
import TOD6_OTHER_END_ACTUAL_POSITIVE_GENUINE_ROW_RESCALE_PRESERVES_THE_WHOLE_UNIT_VECTOR_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- At a real double zero the vector sum of the two inward sheet normals
is intrinsic to the quadrant: the two original faces may be permuted.
The three independent-row tests suffice; the missing fourth row is paid
by eliminating its first component. -/
theorem other_end_actual_same_true_quadrant_has_identical_sum_of_both_inward_unit_vectors
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f g a b : SpaceModel → ℝ)
    (x u w p q : SpaceModel)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h0f : f x = 0) (h0g : g x = 0) (h0a : a x = 0) (h0b : b x = 0)
    (hSame : ∀ᶠ y in 𝓝 x, (0 < f y ∧ 0 < g y) ↔ (0 < a y ∧ 0 < b y))
    (hFu : fderiv ℝ f x u=1) (hGu : fderiv ℝ g x u=0) (hGw : fderiv ℝ g x w=1)
    (hAp : fderiv ℝ a x p=1) (hBp : fderiv ℝ b x p=0) (hBq : fderiv ℝ b x q=1) :
    otherEndWrittenUnitConormal I a x + otherEndWrittenUnitConormal I b x =
      otherEndWrittenUnitConormal I f x + otherEndWrittenUnitConormal I g x := by
  let w' := w - (fderiv ℝ f x w) • u
  let q' := q - (fderiv ℝ a x q) • p
  have hFw : fderiv ℝ f x w'=0 := by simp [w',hFu]
  have hGw' : fderiv ℝ g x w'=1 := by simp [w',hGu,hGw]
  have hAq : fderiv ℝ a x q'=0 := by simp [q',hAp]
  have hBq' : fderiv ℝ b x q'=1 := by simp [q',hBp,hBq]
  rcases other_end_actual_double_sector_positive_rays_are_intrinsic
    (fderiv ℝ f x).toLinearMap (fderiv ℝ g x).toLinearMap
    (fderiv ℝ a x).toLinearMap (fderiv ℝ b x).toLinearMap u w' p q'
    hFu hGu hFw hGw' hAp hBp hAq hBq'
    (fun v hp hq => other_end_actual_same_two_signed_germs_weak_first_order_sector
      f g a b x v hf hg ha hb h0f h0g h0a h0b hSame hp hq)
    (fun v hp hq => other_end_actual_same_two_signed_germs_weak_first_order_sector
      a b f g x v ha hb hf hg h0a h0b h0f h0g (hSame.mono fun _ h => h.symm) hp hq)
    with ⟨c,d,hc,hd,hcA,hdB⟩ | ⟨c,d,hc,hd,hcA,hdB⟩
  · rw [other_end_actual_normalized_raised_native_conormal_invariant_on_positive_row I f a x c hc hcA,
      other_end_actual_normalized_raised_native_conormal_invariant_on_positive_row I g b x d hd hdB]
  · rw [other_end_actual_normalized_raised_native_conormal_invariant_on_positive_row I g a x c hc hcA,
      other_end_actual_normalized_raised_native_conormal_invariant_on_positive_row I f b x d hd hdB,
      add_comm]

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_true_quadrant_has_identical_sum_of_both_inward_unit_vectors
