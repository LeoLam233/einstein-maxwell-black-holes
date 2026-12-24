import STATIONARY_FUTURE_CORE_R2

open Set
open scoped Manifold ContDiff BigOperators
namespace EMClassification

theorem actualFuturePair_negative {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (g : MetricField M) (hl : LorentzSignature g) (V : (y : M) → TVec y) (x : M)
    (u v : TVec x) (hV : g x (V x) (V x) < 0)
    (hu : FutureTimelike g V x u) (hv : FutureTimelike g V x v) : g x u v < 0 := by
  obtain ⟨A,read⟩ := hl x
  have row (a b : TVec x) : g x a b = -(A a 0 * A b 0) +
      (A a 1 * A b 1 + A a 2 * A b 2 + A a 3 * A b 3) := by
    rw [read]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have h₁ : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have h₂ : (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) := rfl
    have h₃ : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
    rw [h₁,h₂,h₃]
    ring
  have spatial (a : TVec x) (ha : g x a a < 0) :
      (A a 1)^2 + (A a 2)^2 + (A a 3)^2 < (A a 0)^2 := by
    rw [row] at ha
    nlinarith only [ha]
  have timeSign (a b : TVec x) (ha : g x a a < 0) (hb : g x b b < 0)
      (ab : g x a b < 0) : 0 < A a 0 * A b 0 := by
    have sq := LorentzSigns.timelikeSpatialPairSquare
      (A a 0) (A a 1) (A a 2) (A a 3) (A b 0) (A b 1) (A b 2) (A b 3)
      (spatial a ha) (spatial b hb)
    rw [row] at ab
    by_contra! hbad
    have nonneg : 0 ≤ -(A a 0 * A b 0) := neg_nonneg.mpr hbad
    have hh : -(A a 0 * A b 0) ≤ -(A a 1 * A b 1 + A a 2 * A b 2 + A a 3 * A b 3) := by
      linarith only [ab]
    have cmp := mul_le_mul hh hh nonneg (nonneg.trans hh)
    nlinarith only [sq,cmp]
  have s₁ := timeSign u (V x) hu.1 hV hu.2
  have s₂ := timeSign v (V x) hv.1 hV hv.2
  have sign : 0 < A u 0 * A v 0 := by
    have pos : 0 < (A u 0 * A v 0) * (A (V x) 0)^2 := by
      convert mul_pos s₁ s₂ using 1
      ring
    exact pos_of_mul_pos_left pos (sq_nonneg _)
  rw [row]
  exact LorentzSigns.timelikePairNegOfTimeProductPos
    (A u 0) (A u 1) (A u 2) (A u 3) (A v 0) (A v 1) (A v 2) (A v 3)
    (spatial u hu.1) (spatial v hv.1) sign

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFarNormalTimeCoeff_pos
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖) :
    0 < -(H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.selectedEnd.normal x)) := by
  have hn := H.selectedEnd.normal_actual x (H.beyond_original_radius.trans hx)
  exact neg_pos.mpr (actualFuturePair_negative H.g H.lorentz H.timeDirection (H.selectedEnd.ι x)
    (H.T (H.selectedEnd.ι x)) (H.selectedEnd.normal x) (H.timelike_direction _)
    (H.future_tail x hx) hn.2.1)

end EMClassification

#print axioms EMClassification.actualFuturePair_negative
#print axioms EMClassification.ClassificationInput.actualFarNormalTimeCoeff_pos
