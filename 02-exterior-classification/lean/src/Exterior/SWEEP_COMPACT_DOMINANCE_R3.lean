import DOC_SWEEP_PHYSICAL_SLOTS_R2
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped BigOperators

namespace EMClassification

/-- A strict timelike margin and finitely many continuous error slots on the same
nonempty compact parameter set admit one domination constant. -/
theorem farCompactDominationControls {X ι : Type*} [TopologicalSpace X]
    [Finite ι] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    (a : X → ℝ) (b : ι → X → ℝ) (ha : ContinuousOn a K)
    (hb : ∀ i, ContinuousOn (b i) K) (hpos : ∀ x ∈ K, 0 < a x) :
    ∃ m B C : ℝ, 0 < m ∧ 0 ≤ B ∧ 1 ≤ C ∧ 3 * B < C * m ∧
      (∀ x ∈ K, m ≤ a x) ∧ (∀ i x, x ∈ K → b i x ≤ B) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne ha
  let m := a x₀
  have hm : 0 < m := hpos x₀ hx₀
  have hbmax (i : ι) : ∃ z : X, ∀ x ∈ K, b i x ≤ b i z := by
    obtain ⟨z, _, hw⟩ := hK.exists_isMaxOn hne (hb i)
    exact ⟨z, fun x hx => hw hx⟩
  choose z hmax using hbmax
  let B : ℝ := ∑ i, max (0:ℝ) (b i (z i))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hslot (i : ι) (x : X) (hx : x ∈ K) : b i x ≤ B := by
    have hmaxi : b i (z i) ≤ max (0:ℝ) (b i (z i)) := le_max_right _ _
    have hsum : max (0:ℝ) (b i (z i)) ≤ B := by
      change max (0:ℝ) (b i (z i)) ≤ ∑ j, max (0:ℝ) (b j (z j))
      exact Finset.single_le_sum (f := fun j => max (0:ℝ) (b j (z j)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
    exact (hmax i x hx).trans (hmaxi.trans hsum)
  let C := 2 + 3 * B / m
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 3) hB) hm.le]
  have hCm : 3 * B < C * m := by
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  exact ⟨m, B, C, hm, hB, hC, hCm, fun x hx => hmin hx, hslot⟩

end EMClassification

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The actual quantified tangent estimate on a fixed compact far-cut path.
`T` is its same stationary generator and `W` its genuine spatial velocity;
the two negative margins and positive bounds are paid by compactness of
that path, not by an assumption on all stationary exterior points. -/
theorem stationaryDominatesFarVelocity (g : MetricField M) (V : (x : M) → TVec x)
    (x : M) (T W : TVec x) (m B C : ℝ) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hdom : 3*B < m*C) (hTT : g x T T ≤ -m) (hTV : g x T (V x) ≤ -m)
    (hTW : g x T W ≤ B) (hWT : g x W T ≤ B)
    (hWW : g x W W ≤ B) (hWV : g x W (V x) ≤ B) :
    FutureTimelike g V x (C • T + W) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hquad := mul_le_mul_of_nonneg_left hTT (sq_nonneg C)
  have hcross₁ := mul_le_mul_of_nonneg_left hTW hCpos.le
  have hcross₂ := mul_le_mul_of_nonneg_left hWT hCpos.le
  have hBscale := mul_le_mul_of_nonneg_left hC hB
  have hstrict := mul_lt_mul_of_pos_left hdom hCpos
  have hlin := mul_le_mul_of_nonneg_left hTV hCpos.le
  constructor
  · have he : g x (C • T + W) (C • T + W) =
        C^2 * g x T T + C*g x T W + C*g x W T + g x W W := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [he]
    nlinarith only [hquad,hcross₁,hcross₂,hBscale,hstrict,hWW]
  · have he : g x (C • T + W) (V x) = C*g x T (V x) + g x W (V x) := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [he]
    nlinarith only [hlin,hWV,hdom,hB]

end EMClassification

open Set

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Pay the compact dominance of the true generator over the true
velocity on one original far-cut leg. No uniform assumption on all legs. -/
theorem ClassificationInput.actualCompactSweepDominance
    (H : ClassificationInput (M:=M) (S:=S)) (c : ℝ → M) {J : Set ℝ}
    (hJ : IsOpen J) (hc : ContMDiffOn RModel STModel 1 c J)
    (hK : Icc (0 : ℝ) 1 ⊆ J)
    (hFar : MapsTo c (Icc (0 : ℝ) 1) (endTail H.selectedEnd.ι H.R)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      FutureTimelike H.g H.timeDirection (c t) (C • H.T (c t) + velocity c t) := by
  let K := Icc (0 : ℝ) 1
  let TT (t : ℝ) := H.g (c t) (H.T (c t)) (H.T (c t))
  let TV (t : ℝ) := H.g (c t) (H.T (c t)) (H.timeDirection (c t))
  let TW (t : ℝ) := H.g (c t) (H.T (c t)) (velocity c t)
  let WT (t : ℝ) := H.g (c t) (velocity c t) (H.T (c t))
  let WW (t : ℝ) := H.g (c t) (velocity c t) (velocity c t)
  let WV (t : ℝ) := H.g (c t) (velocity c t) (H.timeDirection (c t))
  let a (t : ℝ) := min (-TT t) (-TV t)
  let b : Fin 4 → ℝ → ℝ := Fin.cases TW (Fin.cases WT (Fin.cases WW (fun _ => WV)))
  have hs (i j : Fin 3) := (H.sweepPhysicalSlots_continuousOn c hJ hc i j).mono hK
  have hTT : ContinuousOn TT K := hs 0 0
  have hTV : ContinuousOn TV K := hs 0 2
  have ha : ContinuousOn a K := by
    have hTT' := hTT.neg
    have hTV' := hTV.neg
    have haux : ContinuousOn (fun t => (-TT t + -TV t - |(-TT t) - (-TV t)|) / 2) K := by
      refine (((hTT'.add hTV').sub (continuous_abs.comp_continuousOn (hTT'.sub hTV'))).mul
        (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (2:ℝ)⁻¹) K)).congr ?_
      intro t _
      change (-TT t + -TV t - |(-TT t) - (-TV t)|) / 2 =
        (-TT t + -TV t - |(-TT t) - (-TV t)|) * (2:ℝ)⁻¹
      exact div_eq_mul_inv _ _
    refine haux.congr ?_
    intro t _
    dsimp only [a]
    by_cases hh : -TT t ≤ -TV t
    · rw [min_eq_left hh, abs_of_nonpos (sub_nonpos.2 hh)]
      ring
    · have hh' : -TV t ≤ -TT t := (lt_of_not_ge hh).le
      rw [min_eq_right hh', abs_of_nonneg (sub_nonneg.2 hh')]
      ring
  have hb (i : Fin 4) : ContinuousOn (b i) K := by
    refine Fin.cases (hs 0 1) (fun j => ?_) i
    refine Fin.cases (hs 1 0) (fun j' => ?_) j
    exact Fin.cases (hs 1 1) (fun _ => hs 1 2) j'
  have hz (t : ℝ) (ht : t ∈ K) : 0 < a t := by
    have hft : FutureTimelike H.g H.timeDirection (c t) (H.T (c t)) := by
      obtain ⟨y, hy, heq⟩ := hFar ht
      rw [← heq]
      exact H.future_tail y hy
    exact lt_min (neg_pos.2 hft.1) (neg_pos.2 hft.2)
  obtain ⟨m, B, C, _, hB, hC, hdom, hm, hcontrols⟩ :=
    farCompactDominationControls isCompact_Icc ⟨0, le_rfl, zero_le_one⟩ a b ha hb hz
  refine ⟨C, hC, ?_⟩
  intro t ht
  have h1 : TT t ≤ -m := by
    simpa only [neg_neg] using neg_le_neg ((hm t ht).trans (min_le_left _ _))
  have h2 : TV t ≤ -m := by
    simpa only [neg_neg] using neg_le_neg ((hm t ht).trans (min_le_right _ _))
  exact stationaryDominatesFarVelocity H.g H.timeDirection (c t) (H.T (c t)) (velocity c t)
    m B C hB hC (by simpa only [mul_comm] using hdom) h1 h2
    (hcontrols 0 t ht) (hcontrols 1 t ht) (hcontrols 2 t ht) (hcontrols 3 t ht)

end EMClassification

#print axioms EMClassification.farCompactDominationControls
#print axioms EMClassification.stationaryDominatesFarVelocity
#print axioms EMClassification.ClassificationInput.actualCompactSweepDominance
