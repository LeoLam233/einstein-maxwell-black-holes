import integration_tod3.RestActualJointDoubledSources
import integration_tod3.RestActualAnnularQuadraticHolder

/-! On the same harmonic chart the twist uses the physically
raised exterior derivative of the stationary Killing one-form.
The flat part of its time-slot Hodge reads only the actual
spatial curl of g₀i, and the remaining inverse-metric errors
multiply the original one-jet. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Metric Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_Hodge_time_twist_price
    (g B : Cov2) (x : SpaceTimeModel) (K e J L P : ℝ) (P0 : 0≤P)
    (hQ : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (hD : ∀ a b,|restWrittenMetricInv g x a b-originalRestFlatMetric a b|≤e)
    (hJ : ∀ a b,|B x a b|≤J)
    (hL : ∀ a b : Ix3,|B x a.succ b.succ|≤L)
    (hρ : Real.sqrt (-(g x).det)≤P)
    (hSk : ∀ a b,B x a b= -B x b a)
    (i : Ix3) :
    |hodgeTwo g B x 0 i.succ|≤P*(L+16*e*(K+1)*J) := by
  have e0 := (abs_nonneg _).trans (hD 0 0)
  have K0 := (abs_nonneg _).trans (hQ 0 0)
  have L0 := (abs_nonneg _).trans (hL 0 0)
  have J0 := (abs_nonneg _).trans (hJ 0 0)
  have T : restMaxwellAllSlotSize (B x)≤16*J := by
    unfold restMaxwellAllSlotSize
    exact (Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>Finset.sum_le_sum
      (fun b (_ : b∈Finset.univ)=>hJ a b))).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have V (a b : Ix3) : |raiseTwo g B x a.succ b.succ|≤L+16*e*(K+1)*J := by
    have h := rest_actual_Maxwell_raised_minus_flat_price g B x K e hQ hD a.succ b.succ
    rw [rest_flat_raised_spatial_same_slot] at h
    calc
      _≤|raiseTwo g B x a.succ b.succ-B x a.succ b.succ|+|B x a.succ b.succ| := by
        simpa only [sub_add_cancel] using abs_add_le
          (raiseTwo g B x a.succ b.succ-B x a.succ b.succ) (B x a.succ b.succ)
      _≤e*(K+1)*restMaxwellAllSlotSize (B x)+L := add_le_add h (hL a b)
      _≤e*(K+1)*(16*J)+L := add_le_add (mul_le_mul_of_nonneg_left T (by positivity)) (le_refl _)
      _=_ := by ring
  have H (a b : Ix3) (R : hodgeTwo g B x 0 i.succ=
      Real.sqrt (-(g x).det)*raiseTwo g B x a.succ b.succ) :
      |hodgeTwo g B x 0 i.succ|≤P*(L+16*e*(K+1)*J) := by
    rw [R,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hρ (V a b) (abs_nonneg _) P0
  obtain ⟨H₁,H₂,H₃⟩ := rest_actual_Hodge_cyclic_time_slots g B x hSk
  fin_cases i
  · exact H 1 2 H₁
  · exact H 2 0 H₂
  · exact H 0 1 H₃

theorem rest_actual_Komar_time_exterior_spatial_curl_price
    (g : Cov2) (x : SpaceTimeModel) (D T : ℝ)
    (hA : ∀ a b : Ix4,|restWrittenMetricFirst g x a 0 b|≤D)
    (hS : ∀ a b : Ix3,|restWrittenMetricFirst g x a.succ 0 b.succ|≤T) :
    (∀ a b : Ix4,|restWrittenTimeExterior g x a b|≤2*D) ∧
    (∀ a b : Ix3,|restWrittenTimeExterior g x a.succ b.succ|≤2*T) ∧
    (∀ a b : Ix4,restWrittenTimeExterior g x a b= -restWrittenTimeExterior g x b a) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    exact ((abs_sub ..).trans (add_le_add (hA a b) (hA b a))).trans_eq (by ring)
  · intro a b
    exact ((abs_sub ..).trans (add_le_add (hS a b) (hS b a))).trans_eq (by ring)
  · intro a b
    unfold restWrittenTimeExterior
    ring

#print axioms rest_actual_Hodge_time_twist_price
#print axioms rest_actual_Komar_time_exterior_spatial_curl_price
end
end EMClassification.Tod3.RestHarmonic