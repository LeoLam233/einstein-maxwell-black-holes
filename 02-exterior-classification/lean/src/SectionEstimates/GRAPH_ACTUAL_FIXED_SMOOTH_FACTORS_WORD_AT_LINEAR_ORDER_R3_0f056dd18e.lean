import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_WORDS_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.Tod4
open Set Function Filter Topology WedgeEdge
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualNHLinearNativeWordError (K : Set SpaceTimeModel)
    (u : ℝ→SpaceTimeModel→ℝ) : Prop :=
  ∀ I : List Ix4,∃ C≥0,∀ ε∈Ioo (0:ℝ) 1,∀ z∈K,|gncActualOrdinaryWord I (u ε) z|≤C*ε

theorem actualNH_native_word_compose_append
    (I J : List Ix4) (f : SpaceTimeModel→ℝ) :
    gncActualOrdinaryWord (I++J) f=gncActualOrdinaryWord I (gncActualOrdinaryWord J f) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    change (fun z=>fderiv ℝ (gncActualOrdinaryWord (I++J) f) z (eAxis i))=_
    rw [ih]
    rfl

theorem actualNH_native_word_agrees_on_the_same_open_room
    (U : Set SpaceTimeModel) (UO : IsOpen U) (I : List Ix4)
    (f g : SpaceTimeModel→ℝ) (h : EqOn f g U) :
    EqOn (gncActualOrdinaryWord I f) (gncActualOrdinaryWord I g) U := by
  induction I with
  | nil => exact h
  | cons i I ih =>
    intro z Z
    have E : gncActualOrdinaryWord I f=ᶠ[𝓝 z]gncActualOrdinaryWord I g :=
      (UO.eventually_mem Z).mono (fun y Y=>ih Y)
    change fderiv ℝ (gncActualOrdinaryWord I f) z (eAxis i)=
      fderiv ℝ (gncActualOrdinaryWord I g) z (eAxis i)
    rw [E.fderiv_eq]

theorem actualNH_native_word_is_smooth_on_the_same_open_room
    (U : Set SpaceTimeModel) (UO : IsOpen U)
    (f : SpaceTimeModel→ℝ) (F : ContDiffOn ℝ ∞ f U) (I : List Ix4) :
    ContDiffOn ℝ ∞ (gncActualOrdinaryWord I f) U := by
  induction I with
  | nil => exact F
  | cons i I ih => exact gnc_actual_smooth_partial_on_open _ _ UO ih i

theorem actualNH_native_word_add_two_smooth_pieces
    (U : Set SpaceTimeModel) (UO : IsOpen U) (I : List Ix4)
    (f g : SpaceTimeModel→ℝ) (F : ContDiffOn ℝ ∞ f U) (G : ContDiffOn ℝ ∞ g U) :
    EqOn (gncActualOrdinaryWord I (f+g))
      (fun z=>gncActualOrdinaryWord I f z+gncActualOrdinaryWord I g z) U := by
  induction I with
  | nil => intro z _; rfl
  | cons i I ih =>
    intro z Z
    let f' := gncActualOrdinaryWord I f
    let g' := gncActualOrdinaryWord I g
    have a : gncActualOrdinaryWord I (f+g)=ᶠ[𝓝 z](f'+g') :=
      (UO.eventually_mem Z).mono (fun y Y=>ih Y)
    have fD := ((actualNH_native_word_is_smooth_on_the_same_open_room U UO f F I).contDiffAt
      (UO.mem_nhds Z)).differentiableAt (by simp)
    have gD := ((actualNH_native_word_is_smooth_on_the_same_open_room U UO g G I).contDiffAt
      (UO.mem_nhds Z)).differentiableAt (by simp)
    change fderiv ℝ (gncActualOrdinaryWord I (f+g)) z (eAxis i)=_
    rw [a.fderiv_eq,(fD.hasFDerivAt.add gD.hasFDerivAt).fderiv]
    rfl

set_option maxHeartbeats 10000000 in
/-- The normalizing exact physical weights in the fixed scaled
coordinate room are independent of ε. Multiplying by them
preserves the O(ε) budget of every genuine original word,
also when time derivatives strike the other factor. -/
theorem actualNH_multiplication_by_a_fixed_smooth_same_native_factor_preserves_every_linear_scaled_word_error
    (U K : Set SpaceTimeModel) (UO : IsOpen U) (KC : IsCompact K) (KU : K⊆U)
    (f : SpaceTimeModel→ℝ) (F : ContDiffOn ℝ ∞ f U)
    (u : ℝ→SpaceTimeModel→ℝ) (US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) U)
    (rate : ActualNHLinearNativeWordError K u) :
    ActualNHLinearNativeWordError K (fun ε=>f*u ε) := by
  have go (L : List Ix4) : ∀ (f : SpaceTimeModel→ℝ) (_F : ContDiffOn ℝ ∞ f U)
      (u : ℝ→SpaceTimeModel→ℝ) (_US : ∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (u ε) U),
      ActualNHLinearNativeWordError K u →
      ∃ C≥0,∀ ε∈Ioo (0:ℝ) 1,∀ z∈K,|gncActualOrdinaryWord L.reverse (f*u ε) z|≤C*ε := by
    induction L with
    | nil =>
      intro f F u US R
      obtain ⟨A,AB⟩ := KC.exists_bound_of_continuousOn (F.continuousOn.mono KU)
      obtain ⟨B,B₀,BR⟩ := R []
      refine ⟨|A| * B,mul_nonneg (abs_nonneg _) B₀,?_⟩
      intro ε E z Z
      have up : |f z|≤|A| := ((show |f z|≤A from AB z Z)).trans (le_abs_self _)
      change |f z*u ε z|≤_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul up (BR ε E z Z) (abs_nonneg _) (abs_nonneg _)
    | cons i L ih =>
      intro f F u US R
      let fa := gncActualOrdinaryWord [i] f
      let ua (ε : ℝ) := gncActualOrdinaryWord [i] (u ε)
      have faS := actualNH_native_word_is_smooth_on_the_same_open_room U UO f F [i]
      have uaS (ε : ℝ) (E : ε∈Ioo (0:ℝ) 1) :=
        actualNH_native_word_is_smooth_on_the_same_open_room U UO (u ε) (US ε E) [i]
      have uaR : ActualNHLinearNativeWordError K ua := by
        intro J
        obtain ⟨a,a₀,A⟩ := R (J++[i])
        refine ⟨a,a₀,fun ε E z Z=>?_⟩
        rw [←actualNH_native_word_compose_append J [i] (u ε)]
        exact A ε E z Z
      obtain ⟨A,A₀,AB⟩ := ih fa faS u US R
      obtain ⟨B,B₀,BB⟩ := ih f F ua uaS uaR
      refine ⟨A+B,add_nonneg A₀ B₀,?_⟩
      intro ε E z Z
      have e : EqOn (gncActualOrdinaryWord [i] (f*u ε)) (fa*u ε+f*ua ε) U := by
        intro x X
        have fd := ((F.contDiffAt (UO.mem_nhds X)).differentiableAt (by simp))
        have ud := (((US ε E).contDiffAt (UO.mem_nhds X)).differentiableAt (by simp))
        change fderiv ℝ (f*u ε) x (eAxis i)=_
        rw [(fd.hasFDerivAt.mul ud.hasFDerivAt).fderiv]
        change _ = fderiv ℝ f x (eAxis i)*u ε x+f x*fderiv ℝ (u ε) x (eAxis i)
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
        ring
      rw [List.reverse_cons,actualNH_native_word_compose_append]
      rw [actualNH_native_word_agrees_on_the_same_open_room U UO L.reverse _ _ e (KU Z)]
      rw [actualNH_native_word_add_two_smooth_pieces U UO L.reverse (fa*u ε) (f*ua ε)
        (faS.mul (US ε E)) (F.mul (uaS ε E)) (KU Z)]
      exact (abs_add_le _ _).trans ((add_le_add (AB ε E z Z) (BB ε E z Z)).trans_eq (by ring))
  intro I
  simpa only [List.reverse_reverse] using go I.reverse f F u US rate

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_multiplication_by_a_fixed_smooth_same_native_factor_preserves_every_linear_scaled_word_error
