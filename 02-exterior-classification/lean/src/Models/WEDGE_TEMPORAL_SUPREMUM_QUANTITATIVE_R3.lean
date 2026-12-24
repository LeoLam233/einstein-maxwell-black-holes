import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! C30R L1661–1688. Dynamic-programming step for the actual
widened-cone paths. The output sharp increase survives arbitrary
(noncontinuous) value functions: continuity does not enter until
averaging. The same typed length and initial-point boost are kept. -/
namespace EMClassification.WedgeEdge
open Set
noncomputable section
set_option autoImplicit false

structure TemporalPathLengthSystem (X:Type*) where
  path : X→X→ℝ→Prop
  reflect (x:X) : path x x 0
  compose {a b c:X} {u v:ℝ} : path a b u→path b c v→path a c (u+v)
  lengthBound : ℝ
  nonnegBound : 0≤lengthBound
  bounded {a b:X} {u:ℝ} : path a b u→u≤lengthBound

def temporalValueSet {X:Type*} (P:TemporalPathLengthSystem X)
    (F:Set X) (C:ℝ) (x:X) : Set ℝ := by
  classical
  exact {v|∃ a u,P.path a x u ∧ v=u+(if a∈F then C else 0)}

noncomputable def temporalValue {X:Type*} (P:TemporalPathLengthSystem X)
    (F:Set X) (C:ℝ) (x:X) : ℝ := by
  classical
  exact sSup (temporalValueSet P F C x)

theorem temporal_value_well_bounded
    {X:Type*} (P:TemporalPathLengthSystem X) (F:Set X) (C:ℝ) (C₀:0≤C) (x:X) :
    (temporalValueSet P F C x).Nonempty ∧ BddAbove (temporalValueSet P F C x) := by
  classical
  constructor
  · refine ⟨0+(if x∈F then C else 0),x,0,P.reflect x,rfl⟩
  · refine ⟨P.lengthBound+C,?_⟩
    rintro _ ⟨a,u,hu,rfl⟩
    split <;> linarith only [P.bounded hu,C₀]

theorem temporal_value_increases_by_actual_length
    {X:Type*} (P:TemporalPathLengthSystem X) (F:Set X) (C:ℝ) (C₀:0≤C)
    {x y:X} {u:ℝ} (h:P.path x y u) :
    temporalValue P F C x+u≤temporalValue P F C y := by
  classical
  have lhs := (temporal_value_well_bounded P F C C₀ x).1
  have rhs := (temporal_value_well_bounded P F C C₀ y).2
  apply (le_sub_iff_add_le).1
  apply csSup_le lhs
  rintro v ⟨a,w,hw,rfl⟩
  have incl : w+u+(if a∈F then C else 0)∈temporalValueSet P F C y :=
    ⟨a,w+u,P.compose hw h,rfl⟩
  have A := le_csSup rhs incl
  change _≤temporalValue P F C y at A
  linarith only [A]

theorem temporal_value_original_sets_have_gap
    {X:Type*} (P:TemporalPathLengthSystem X) (F B:Set X)
    (C:ℝ) (m:P.lengthBound<C)
    (sep:∀ a∈F,∀ b∈B,∀ u:ℝ,¬P.path a b u) :
    (∀ a∈F, (C-P.lengthBound)/2≤temporalValue P F C a-(C+P.lengthBound)/2) ∧
    (∀ b∈B, temporalValue P F C b-(C+P.lengthBound)/2≤-(C-P.lengthBound)/2) := by
  classical
  have C₀ : 0≤C := P.nonnegBound.trans m.le
  constructor
  · intro a af
    have D : C∈temporalValueSet P F C a := ⟨a,0,P.reflect a,by simp [af]⟩
    have h := le_csSup (temporal_value_well_bounded P F C C₀ a).2 D
    change C≤temporalValue P F C a at h
    linarith only [h]
  · intro b bb
    have h : temporalValue P F C b≤P.lengthBound := by
      apply csSup_le (temporal_value_well_bounded P F C C₀ b).1
      rintro _ ⟨a,v,hv,rfl⟩
      have K : a∉F := fun af=>sep a af b bb v hv
      simpa [K] using P.bounded hv
    linarith only [h]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.temporal_value_well_bounded
#print axioms EMClassification.WedgeEdge.temporal_value_increases_by_actual_length
#print axioms EMClassification.WedgeEdge.temporal_value_original_sets_have_gap
