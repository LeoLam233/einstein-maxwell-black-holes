import CAUSAL
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

def positiveAffineCut (a b : ℝ) (t : ℝ) : ℝ := a + (b-a)*t

theorem positiveAffineCut_mem_closed {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : positiveAffineCut a b t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold positiveAffineCut
  have h₀ := mul_nonneg (sub_nonneg.mpr hab) ht.1
  have h₁ := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
  exact ⟨by linarith only [ha,h₀], by linarith only [hb,h₁]⟩

theorem positiveAffineCut_mem_open {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : positiveAffineCut a b t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold positiveAffineCut
  have h₀ := mul_pos (sub_pos.mpr hab) ht.1
  have h₁ := mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr hab)
  exact ⟨by linarith only [ha,h₀], by linarith only [hb,h₁]⟩

theorem positiveAffineCut_hasDerivAt (a b t : ℝ) : HasDerivAt (positiveAffineCut a b) (b-a) t := by
  change HasDerivAt (fun z : ℝ => a + (b-a)*z) (b-a) t
  simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul (b-a)).const_add a)

/-- The actual velocity after positive affine rescaling of a piece, at the
same physical event and in the same tangent fibre. -/
theorem velocity_positiveAffineCut (c : ℝ → M) (a b t : ℝ)
    (hc : MDifferentiableAt RModel STModel c (positiveAffineCut a b t)) :
    velocity (c ∘ positiveAffineCut a b) t = (b-a) • velocity c (positiveAffineCut a b t) := by
  let α := positiveAffineCut a b
  have hd := positiveAffineCut_hasDerivAt a b t
  have ha : MDifferentiableAt RModel RModel α t :=
    mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
  have hinner : mfderiv RModel RModel α t (show TangentSpace RModel t from (1 : ℝ)) =
      (show TangentSpace RModel (α t) from (b-a : ℝ)) := by
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ (b-a)
  have hcomp : mfderiv RModel STModel (c ∘ α) t =
      (mfderiv RModel STModel c (α t)).comp (mfderiv RModel RModel α t) :=
    mfderiv_comp t hc ha
  change mfderiv RModel STModel (c ∘ α) t (show TangentSpace RModel t from (1 : ℝ)) =
    (b-a) • mfderiv RModel STModel c (α t) (show TangentSpace RModel (α t) from (1 : ℝ))
  rw [hcomp, ContinuousLinearMap.comp_apply, hinner]
  have hh := (mfderiv RModel STModel c (α t)).map_smul (b-a)
    (show TangentSpace RModel (α t) from (1 : ℝ))
  have hunit : (b-a) • (show TangentSpace RModel (α t) from (1 : ℝ)) =
      (show TangentSpace RModel (α t) from (b-a : ℝ)) := by
    change (b-a) * (1 : ℝ) = b-a
    exact mul_one _
  rw [hunit] at hh
  exact hh

/-- Restrict the same physical witness to a nontrivial closed time segment.
The source regularity imposed on points of Ioo is sufficient. -/
theorem timelikePiece_positiveAffineCut (g : MetricField M) (V : (x : M) → TVec x)
    (c : ℝ → M) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hcont : ContinuousOn c (Set.Icc (0 : ℝ) 1))
    (hvel : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureTimelike g V (c t) (velocity c t)) :
    TimelikePiece g V (c a) (c b) := by
  let α := positiveAffineCut a b
  have hα : Continuous α := by unfold α positiveAffineCut; fun_prop
  refine ⟨c ∘ α, ?_, ?_, hcont.comp hα.continuousOn ?_, ?_⟩
  · simp [α,positiveAffineCut]
  · change c (a+(b-a)*1) = c b
    exact congrArg c (by ring)
  · intro t ht
    exact positiveAffineCut_mem_closed ha hab.le hb ht
  · intro t ht
    have hc := hvel (α t) (positiveAffineCut_mem_open ha hab hb ht)
    have hd := positiveAffineCut_hasDerivAt a b t
    have htime : MDifferentiableAt RModel RModel α t :=
      mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
    refine ⟨hc.1.comp t htime, ?_⟩
    change FutureTimelike g V (c (α t)) (velocity (c ∘ α) t)
    rw [velocity_positiveAffineCut c a b t hc.1]
    have hs : 0 < b-a := sub_pos.mpr hab
    rcases hc.2 with ⟨hvv, hvV⟩
    constructor
    · simpa [map_smul,smul_eq_mul,mul_assoc] using mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs hvv)
    · simpa [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg hs hvV

end EMClassification

#print axioms EMClassification.positiveAffineCut_mem_open
#print axioms EMClassification.velocity_positiveAffineCut
#print axioms EMClassification.timelikePiece_positiveAffineCut
