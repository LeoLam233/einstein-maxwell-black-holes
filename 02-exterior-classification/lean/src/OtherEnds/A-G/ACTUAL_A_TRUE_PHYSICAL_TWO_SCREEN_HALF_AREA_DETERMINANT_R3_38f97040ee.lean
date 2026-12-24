import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
open Set
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- An explicit usable radius may be selected by controlling just
three physical metric readings to a quarter of their Euclidean values. -/
theorem other_end_actual_near_unit_native_screen_gram_controls_every_direction_and_its_area
    (B:ChartBilinear) (U V:SpaceTimeModel) (hS:B V U=B U V)
    (hA:(3:ℝ)/4<B U U ∧ B U U<5/4) (hD:(3:ℝ)/4<B V V ∧ B V V<5/4)
    (hC:-(1:ℝ)/4<B U V ∧ B U V<1/4) :
    1/2<B U U*B V V-(B U V)^2 ∧ ∀ a b:ℝ,
      (a^2+b^2)/2≤B (a • U+b • V) (a • U+b • V) ∧
      B (a • U+b • V) (a • U+b • V)≤2*(a^2+b^2) := by
  let A:=B U U
  let D:=B V V
  let offDiag:=B U V
  change (3:ℝ)/4<A ∧ A<5/4 at hA
  change (3:ℝ)/4<D ∧ D<5/4 at hD
  change -(1:ℝ)/4<offDiag ∧ offDiag<1/4 at hC
  have hAC : 9/16 < A*D := by
    have h₁:=mul_lt_mul_of_pos_right hA.1 (show 0<D by linarith [hD.1])
    have h₂:=mul_lt_mul_of_pos_left hD.1 (by norm_num : (0:ℝ)<3/4)
    linarith only [h₁,h₂]
  have hC₂ : offDiag^2<1/16 := by nlinarith only [mul_pos (sub_pos.mpr hC.2) (sub_pos.mpr hC.1)]
  refine ⟨?_,?_⟩
  · change 1/2<A*D-offDiag^2
    linarith
  intro a b
  have hB : B (a • U+b • V) (a • U+b • V)=A*a^2+2*offDiag*a*b+D*b^2 := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hS,A,D,offDiag]
    ring
  rw [hB]
  have hAl:=mul_le_mul_of_nonneg_right hA.1.le (sq_nonneg a)
  have hDl:=mul_le_mul_of_nonneg_right hD.1.le (sq_nonneg b)
  have hAu:=mul_le_mul_of_nonneg_right hA.2.le (sq_nonneg a)
  have hDu:=mul_le_mul_of_nonneg_right hD.2.le (sq_nonneg b)
  have hP : 0≤1/4+offDiag := by linarith [hC.1]
  have hM : 0≤1/4-offDiag := by linarith [hC.2]
  have hPlusPlus:=mul_nonneg hP (sq_nonneg (a+b))
  have hMinusMinus:=mul_nonneg hM (sq_nonneg (a-b))
  have hPlusMinus:=mul_nonneg hP (sq_nonneg (a-b))
  have hMinusPlus:=mul_nonneg hM (sq_nonneg (a+b))
  constructor
  · nlinarith only [hAl,hDl,hPlusPlus,hMinusMinus]
  · nlinarith only [hAu,hDu,hPlusMinus,hMinusPlus,sq_nonneg a,sq_nonneg b]

end
end EMClassification
#print axioms EMClassification.other_end_actual_near_unit_native_screen_gram_controls_every_direction_and_its_area
