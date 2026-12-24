import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2
import Mathlib.Tactic.FinCases

/-! Star of a covector as insertion into the signed physical volume.
This is the exact three-form needed for the Komar and Maxwell wedge
comparison; it transports by the same actual determinant as * on two. -/
namespace EMClassification.Tod4
open scoped BigOperators Matrix
open Tod3.StationaryTransform
noncomputable section

abbrev RealSlots := Ix4 → ℝ

def volumeColumns (a b c d : RealSlots) : FourMatrix :=
  Matrix.of (fun i : Ix4 => ![a i,b i,c i,d i])

def axisSlots (i : Ix4) : RealSlots := Pi.single i 1

def signedStarOneEval (g : FourMatrix) (s : ℝ) (u : RealSlots)
    (a b c : RealSlots) : ℝ :=
  (s * Real.sqrt (-g.det)) * (volumeColumns (g⁻¹ *ᵥ u) a b c).det

theorem volumeColumns_matrix_mul (J : FourMatrix) (a b c d : RealSlots) :
    J * volumeColumns a b c d = volumeColumns (J *ᵥ a) (J *ᵥ b) (J *ᵥ c) (J *ᵥ d) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, Matrix.mulVec,dotProduct,volumeColumns]

theorem actualSignedStarOne_covariant
    (g g' J : FourMatrix) (s s' : ℝ) (u u' a b c : RealSlots)
    (hS : s = 1 ∨ s = -1) (hS' : s' = 1 ∨ s' = -1)
    (hg : g.det < 0) (hg' : g'.det < 0)
    (hMet : g' = J.transpose*g*J) (hCov : u' = J.transpose *ᵥ u)
    (hPos : 0 < s'*s*J.det) :
    signedStarOneEval g' s' u' a b c =
      signedStarOneEval g s u (J *ᵥ a) (J *ᵥ b) (J *ᵥ c) := by
  have hJ0 : J.det ≠ 0 := by
    intro h
    rw [h,mul_zero] at hPos
    exact (lt_irrefl _ hPos)
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ0
  have hInv := actualInverseMetric_congruence g g' J
    (isUnit_iff_ne_zero.mpr hg.ne) (isUnit_iff_ne_zero.mpr hg'.ne) hJ hMet
  have hv : J *ᵥ (g'⁻¹ *ᵥ u') = g⁻¹ *ᵥ u := by
    rw [hCov,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hInv]
  have hVol := signedLorentzVolume_pullback g g' J s' s hS' hS hg hg' hMet hPos
  unfold signedStarOneEval
  rw [hVol, mul_assoc,← Matrix.det_mul,volumeColumns_matrix_mul,hv]

theorem actualVolumeAxisEval (q : RealSlots) (i j k : Ix4) :
    (volumeColumns q (axisSlots i) (axisSlots j) (axisSlots k)).det =
      ∑ a : Ix4, leviCivita a i j k * q a := by
  let J := volumeColumns q (axisSlots i) (axisSlots j) (axisSlots k)
  have h : sampledColumns J 0 1 2 3 = J := by
    ext a b
    fin_cases b <;> rfl
  change J.det = _
  conv_lhs => rw [← h,← actual_volume_determinant J 0 1 2 3]
  simp [J,volumeColumns,axisSlots,Pi.single_apply,mul_ite, Finset.sum_ite_eq']

theorem signedStarOneAxis_physical
    (g : FourMatrix) (s : ℝ) (u : RealSlots) (i j k : Ix4) :
    signedStarOneEval g s u (axisSlots i) (axisSlots j) (axisSlots k) =
      (s * Real.sqrt (-g.det)) * ∑ a : Ix4, leviCivita a i j k * ((g⁻¹) *ᵥ u) a := by
  unfold signedStarOneEval
  rw [actualVolumeAxisEval]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualSignedStarOne_covariant
#print axioms EMClassification.Tod4.actualVolumeAxisEval
#print axioms EMClassification.Tod4.signedStarOneAxis_physical