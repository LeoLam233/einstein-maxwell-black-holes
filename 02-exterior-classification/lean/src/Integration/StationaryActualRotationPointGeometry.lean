import integration_tod3.StationaryActualWrittenSelfDual
import integration_tod3.StationaryActualAngleInitialValue
import Mathlib.Tactic.NoncommRing

/-! Same real g' has the pointwise Lorentz frame used to convert
its unrotated-rank and truly pulled Maxwell/Killing slots, even
where the stationary Killing vector itself is null. -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci Tod4
open scoped BigOperators
noncomputable section

theorem actual_conformal_Lorentz_frame (g J : R4) (D : ℝ)
    (hJ : IsUnit J.det) (hg : g=J.transpose*ηLorentzFour*J) (hD : 0<D) :
    let L := Real.sqrt D • J
    IsUnit L.det ∧ D • g=L.transpose*ηLorentzFour*L := by
  let b := Real.sqrt D
  let L := b • J
  have hb : b≠0 := (Real.sqrt_pos.mpr hD).ne'
  constructor
  · change IsUnit (b • J).det
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hb).pow _).mul hJ
  · change D • g=(b • J).transpose*ηLorentzFour*(b • J)
    rw [Matrix.transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
    have b2 : b*b=D := by
      unfold b
      rw [←sq,Real.sq_sqrt hD.le]
    rw [b2,hg]

theorem actual_registered_rank_Lorentz_frame (g J : R4) (T w : V4) (D : ℝ)
    (hJ : IsUnit J.det) (hg : g=J.transpose*ηLorentzFour*J) (hD : 0<D)
    (hW : (∑ i,T i*w i)=1-D) :
    let L := (Real.sqrt D • J)*actualRankA T w D
    IsUnit L.det ∧ actualRankMetric g T w D=L.transpose*ηLorentzFour*L := by
  let B := Real.sqrt D • J
  let A := actualRankA T w D
  have hB := actual_conformal_Lorentz_frame g J D hJ hg hD
  have hA : IsUnit A.det := by
    unfold A
    rw [actual_rank_det T w D hD.ne' hW]
    exact isUnit_iff_ne_zero.mpr (one_div_ne_zero hD.ne')
  constructor
  · change IsUnit (B*A).det
    rw [Matrix.det_mul]
    exact hB.1.mul hA
  · change D • (A.transpose*g*A)=(B*A).transpose*ηLorentzFour*(B*A)
    rw [Matrix.transpose_mul,←smul_mul_assoc,←mul_smul_comm]
    change A.transpose*(D • g)*A=_
    rw [hB.2]
    simp only [B,mul_assoc]

theorem actual_complexScale_alternating (P : Two) (z : ℂ) (hP : skew P) :
    skew (scaleForm z P) := by
  intro i j
  unfold scaleForm
  rw [hP i j,mul_neg]

theorem actual_complexPull_alternating (A : Ix→Ix→ℂ) (P : Two) (hP : skew P) :
    skew (pullActualTwo A P) := by
  intro i j
  unfold pullActualTwo
  rw [←Finset.sum_neg_distrib,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [hP a b]
  ring

theorem actual_registered_angle_alternating
    (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel)
    (hF : skew (F x)) (hH : skew (H x)) :
    skew (registeredAngleFirst U Φ F H w t x) ∧
      skew (registeredAngleSecond U H w t x) := by
  have Z₁ : skew (writtenAngleZFirst (U x) (Φ x) (F x) (H x) t) := by
    intro i j
    unfold writtenAngleZFirst gAngle rotatedG
    rw [hF i j,hH i j]
    simp only [mul_neg,neg_div]
    ring
  have Z₂ : skew (writtenAngleZSecond (U x) (H x) t) := by
    intro i j
    unfold writtenAngleZSecond secondZ rotatedG
    rw [hH i j]
    simp only [mul_neg,neg_div]
    ring
  exact ⟨actual_complexScale_alternating _ _ (actual_complexPull_alternating _ _ Z₁),
    actual_complexScale_alternating _ _ (actual_complexPull_alternating _ _ Z₂)⟩

#print axioms actual_conformal_Lorentz_frame
#print axioms actual_registered_rank_Lorentz_frame
#print axioms actual_registered_angle_alternating
end
end EMClassification.Tod3.StationaryTransform

