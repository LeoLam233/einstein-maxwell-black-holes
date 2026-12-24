import TOD4_HODGE_SIGNED_DENSITY
import TOD4_HODGE_MATRIX_NATURALITY_R2
import integration_tod3.StationaryVolumePullback

/-! Explicit all-four-slot bridge to the actual dual of a metric
two-form; valid for any invertible transition with the same orientation. -/
namespace EMClassification.Tod4
open scoped BigOperators
noncomputable section

theorem sum_four_rotation (f : Ix4 → Ix4 → Ix4 → Ix4 → ℝ) :
    (∑ d : Ix4, ∑ a : Ix4, ∑ b : Ix4, ∑ c : Ix4, f a b c d) =
      ∑ a : Ix4, ∑ b : Ix4, ∑ c : Ix4, ∑ d : Ix4, f a b c d := by
  calc
    _ = (∑ a : Ix4, ∑ d : Ix4, ∑ b : Ix4, ∑ c : Ix4, f a b c d) := Finset.sum_comm
    _ = (∑ a : Ix4, ∑ b : Ix4, ∑ d : Ix4, ∑ c : Ix4, f a b c d) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
theorem hodge_epsilon_actual_matrix_receipt (J : FourMatrix) (i j : Ix4) :
    J.transpose * hodgeFirstPairPull J i j * J = J.det • leviPairMatrix i j := by
  ext k l
  change (J.transpose * hodgeFirstPairPull J i j * J) k l =
      J.det * leviCivita i j k l
  rw [← Tod3.StationaryTransform.actual_leviCivita_pullback J i j k l]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,hodgeFirstPairPull,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,leviPairMatrix,
    Finset.sum_mul,Finset.mul_sum]
  rw [← sum_four_rotation (fun a b c d => leviCivita a b c d*J a i*J b j*J c k*J d l)]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

def physicalPointDual (g F : FourMatrix) (s : ℝ) : FourMatrix :=
  signedHodgeMatrix (s * Real.sqrt (-g.det)) ((g⁻¹*F)*(g⁻¹).transpose)

theorem physicalPointDual_eq_coord (g F : Cov2) (x : SpaceTimeModel) (s : ℝ) (i j : Ix4) :
    physicalPointDual (g x) (F x) s i j = s * hodgeTwo g F x i j := by
  rw [hodgeTwo, raiseTwo_matrix_product]
  unfold physicalPointDual signedHodgeMatrix
  ring

theorem physicalPointDual_covariant
    (g g' F F' J : FourMatrix) (a b : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hg : g.det < 0) (hg' : g'.det < 0)
    (hMet : g' = J.transpose*g*J) (hForm : F' = J.transpose*F*J)
    (hPos : 0 < a*b*J.det) :
    physicalPointDual g' F' a = J.transpose * physicalPointDual g F b * J := by
  have hJ : J.det ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hPos
    exact (lt_irrefl _ hPos)
  exact hodgeNatural_with_actual_volume J _ _ _ _
    (signedLorentzVolume_pullback g g' J a b ha hb hg hg' hMet hPos)
    (actualRaisedTensor_covariance g g' F F' J
      (isUnit_iff_ne_zero.mpr hg.ne) (isUnit_iff_ne_zero.mpr hg'.ne)
      (isUnit_iff_ne_zero.mpr hJ) hMet hForm)
    (hodge_epsilon_actual_matrix_receipt J)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.hodge_epsilon_actual_matrix_receipt
#print axioms EMClassification.Tod4.physicalPointDual_eq_coord
#print axioms EMClassification.Tod4.physicalPointDual_covariant