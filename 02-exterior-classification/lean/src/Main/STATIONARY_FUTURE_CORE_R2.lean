import INPUT_FOUNDATION
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators

namespace EMClassification.LorentzSigns

/-- In the actual Lorentz orthonormal frame, the mixed spatial pairing is
strictly smaller in magnitude than the product of time components. This gives
nonvanishing against a timelike reference without assuming that reference to
be stationary. -/
theorem timelikeSpatialPairSquare
    (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : ℝ)
    (hu : u₁^2 + u₂^2 + u₃^2 < u₀^2)
    (hv : v₁^2 + v₂^2 + v₃^2 < v₀^2) :
    (u₁*v₁ + u₂*v₂ + u₃*v₃)^2 < (u₀*v₀)^2 := by
  have hu0 : 0 ≤ u₁^2 + u₂^2 + u₃^2 := by positivity
  have hv0 : 0 ≤ v₁^2 + v₂^2 + v₃^2 := by positivity
  have hdot : (u₁*v₁ + u₂*v₂ + u₃*v₃)^2 ≤
      (u₁^2 + u₂^2 + u₃^2) * (v₁^2 + v₂^2 + v₃^2) := by
    nlinarith only [sq_nonneg (u₁*v₂-u₂*v₁), sq_nonneg (u₁*v₃-u₃*v₁), sq_nonneg (u₂*v₃-u₃*v₂)]
  have hprod₁ := mul_le_mul_of_nonneg_right hu.le hv0
  have hprod₂ := mul_lt_mul_of_pos_left hv (lt_of_le_of_lt hu0 hu)
  nlinarith only [hdot.trans_lt (hprod₁.trans_lt hprod₂)]

theorem timelikePairNegOfTimeProductPos
    (u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : ℝ)
    (hu : u₁^2 + u₂^2 + u₃^2 < u₀^2)
    (hv : v₁^2 + v₂^2 + v₃^2 < v₀^2)
    (horient : 0 < u₀*v₀) :
    -(u₀*v₀) + (u₁*v₁ + u₂*v₂ + u₃*v₃) < 0 := by
  have hs := timelikeSpatialPairSquare u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ hu hv
  by_contra! h
  have hh : u₀*v₀ ≤ u₁*v₁ + u₂*v₂ + u₃*v₃ := by linarith only [h]
  have hsp := mul_le_mul hh hh horient.le (horient.le.trans hh)
  nlinarith only [hs, hsp]

end EMClassification.LorentzSigns

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- In the real given Lorentzian metric no two strictly timelike tangent
vectors at the same physical point can be orthogonal. Use the frame supplied
by the original Lorentz signature, without changing the point or metric. -/
theorem actualTimelike_pair_ne_zero (g : MetricField M) (hl : LorentzSignature g)
    (x : M) (u v : TVec x) (hu : g x u u < 0) (hv : g x v v < 0) : g x u v ≠ 0 := by
  obtain ⟨A,hA⟩ := hl x
  have row (a b : TVec x) : g x a b = -(A a 0 * A b 0) +
      (A a 1 * A b 1 + A a 2 * A b 2 + A a 3 * A b 3) := by
    rw [hA]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h₁ : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have h₂ : (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) := rfl
    have h₃ : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
    rw [h₁,h₂,h₃]
    ring
  have hU : (A u 1)^2 + (A u 2)^2 + (A u 3)^2 < (A u 0)^2 := by
    rw [row] at hu
    nlinarith only [hu]
  have hV : (A v 1)^2 + (A v 2)^2 + (A v 3)^2 < (A v 0)^2 := by
    rw [row] at hv
    nlinarith only [hv]
  have hsq := LorentzSigns.timelikeSpatialPairSquare
    (A u 0) (A u 1) (A u 2) (A u 3) (A v 0) (A v 1) (A v 2) (A v 3) hU hV
  intro zero
  rw [row] at zero
  have he : A u 1 * A v 1 + A u 2 * A v 2 + A u 3 * A v 3 = A u 0 * A v 0 := by
    linarith only [zero]
  rw [he] at hsq
  exact lt_irrefl _ hsq

end EMClassification

namespace EMClassification

/-- Applied to the actual continuous metric pairing of a stationary pushed
tangent with the original reference time field along the same orbit. -/
theorem realPairing_stays_negative (f : ℝ → ℝ) (hc : Continuous f)
    (hne : ∀ t, f t ≠ 0) (h0 : f 0 < 0) (t : ℝ) : f t < 0 := by
  by_contra ht
  have hnon : 0 ≤ f t := le_of_not_gt ht
  have hconn : IsPreconnected (Set.range f) := isPreconnected_range hc
  have hord : Set.OrdConnected (Set.range f) := isPreconnected_iff_ordConnected.mp hconn
  have hz : (0 : ℝ) ∈ Set.range f := hord.out (Set.mem_range_self (0 : ℝ)) (Set.mem_range_self t)
    ⟨h0.le, hnon⟩
  obtain ⟨s,hs⟩ := hz
  exact hne s hs

end EMClassification

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Under the actual stationary metric pullback, the same true timelike
vector stays future oriented if its metric pairing with the existing time
direction is continuous along the actual real orbit. The remaining
continuous-coordinate derivative is a proven separate obligation of the
original joint smooth flow, not stationarity of the time reference. -/
theorem actual_stationary_future_of_pairing_continuous (g : MetricField M)
    (V : (x : M) → TVec x) (φ : StationaryFlow M)
    (hL : LorentzSignature g) (hV : ∀ y, g y (V y) (V y) < 0)
    (hφ : StationaryTensor φ g) (x : M) (w : TVec x) (hw : FutureTimelike g V x w)
    (hc : Continuous (fun s => g (φ.eval s x) (mfderiv STModel STModel (φ.eval s) x w) (V (φ.eval s x))))
    (t : ℝ) : FutureTimelike g V (φ.eval t x) (mfderiv STModel STModel (φ.eval t) x w) := by
  let pairing : ℝ → ℝ := fun s => g (φ.eval s x) (mfderiv STModel STModel (φ.eval s) x w) (V (φ.eval s x))
  have hn (s : ℝ) : g (φ.eval s x)
      (mfderiv STModel STModel (φ.eval s) x w) (mfderiv STModel STModel (φ.eval s) x w) < 0 := by
    rw [← (hφ s).2 x w w]
    exact hw.1
  have hne : ∀ s, pairing s ≠ 0 := fun s =>
    actualTimelike_pair_ne_zero g hL (φ.eval s x) _ _ (hn s) (hV (φ.eval s x))
  have hf0 : φ.eval 0 = id := funext φ.zero
  have hzero : pairing 0 < 0 := by
    unfold pairing
    rw [hf0, mfderiv_id]
    exact hw.2
  exact ⟨hn t,realPairing_stays_negative pairing hc hne hzero t⟩

end EMClassification

#print axioms EMClassification.LorentzSigns.timelikeSpatialPairSquare
#print axioms EMClassification.LorentzSigns.timelikePairNegOfTimeProductPos
#print axioms EMClassification.actualTimelike_pair_ne_zero
#print axioms EMClassification.realPairing_stays_negative
#print axioms EMClassification.actual_stationary_future_of_pairing_continuous
