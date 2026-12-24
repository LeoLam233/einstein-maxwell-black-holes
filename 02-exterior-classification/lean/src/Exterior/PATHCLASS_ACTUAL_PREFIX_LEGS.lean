import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith

open Set

namespace EMClassification

def actualUnitIntervalAffineLeg (a b : unitInterval) : Path a b where
  toFun t := ⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ),by
    have h₀ : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr t.property.2
    have ht : 0 ≤ (t:ℝ) := t.property.1
    refine ⟨add_nonneg (mul_nonneg h₀ a.property.1) (mul_nonneg ht b.property.1),?_⟩
    have ha := mul_le_mul_of_nonneg_left a.property.2 h₀
    have hb := mul_le_mul_of_nonneg_left b.property.2 ht
    nlinarith only [ha,hb]⟩
  continuous_toFun :=
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

/-- The genuinely reparametrized subpath of the given base path; both
directions are allowed because the universal-cover construction is
topological, not a causal restriction. -/
def actualPathClockLeg (p : Path x₀ x₁) (a b : unitInterval) : Path (p a) (p b) :=
  (actualUnitIntervalAffineLeg a b).map p.continuous

theorem actualPathClockLeg_homotopic_trans (p : Path x₀ x₁) (a b c : unitInterval) :
    ((actualPathClockLeg p a b).trans (actualPathClockLeg p b c)).Homotopic
      (actualPathClockLeg p a c) := by
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  have h := SimplyConnectedSpace.paths_homotopic
    ((actualUnitIntervalAffineLeg a b).trans (actualUnitIntervalAffineLeg b c))
    (actualUnitIntervalAffineLeg a c)
  have h' := h.map p.toContinuousMap
  rw [Path.map_trans] at h'
  exact h'

def actualPathPrefix (p : Path x₀ x₁) (t : unitInterval) : Path x₀ (p t) :=
  (actualPathClockLeg p 0 t).cast p.source.symm rfl

/-- The signed continuation of one initial path prefix has exactly
the same path class as the longer prefix, also when reading backwards. -/
theorem actualPathPrefix_trans_clockLeg (p : Path x₀ x₁) (s t : unitInterval) :
    ((actualPathPrefix p s).trans (actualPathClockLeg p s t)).Homotopic
      (actualPathPrefix p t) := by
  have h := (actualPathClockLeg_homotopic_trans p 0 s t).pathCast p.source.symm
    (rfl : p t = p t)
  rw [Path.cast_trans _ _ p.source.symm rfl rfl,Path.cast_rfl_rfl] at h
  exact h

end EMClassification

#print axioms EMClassification.actualPathClockLeg_homotopic_trans
#print axioms EMClassification.actualPathPrefix_trans_clockLeg
