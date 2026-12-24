import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The C30R end time matching is one fixed smooth maximum and
minimum. Its exact plateau identities are proved before any
spacetime chart or causal cone is chosen. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

structure ActualStationarySmoothAbs where
  value : ℝ→ℝ
  deriv : ℝ→ℝ
  smooth : ContDiff ℝ ∞ value
  hasDeriv : ∀ x,HasDerivAt value (deriv x) x
  derivativeBounds : ∀ x,deriv x∈Icc (-1:ℝ) 1
  majorant : ∀ x,|x|≤value x
  exactOutside : ∀ x,1≤|x|→value x=|x|

def ActualStationarySmoothAbs.softMax (m : ActualStationarySmoothAbs) (x y : ℝ) : ℝ :=
  (x+y+m.value (x-y))/2

def ActualStationarySmoothAbs.softMin (m : ActualStationarySmoothAbs) (x y : ℝ) : ℝ :=
  -m.softMax (-x) (-y)

theorem ActualStationarySmoothAbs.softMax_bounds
    (m : ActualStationarySmoothAbs) (x y : ℝ) : x≤m.softMax x y ∧ y≤m.softMax x y := by
  have h := m.majorant (x-y)
  have hx := le_abs_self (x-y)
  have hy := neg_le_abs (x-y)
  unfold ActualStationarySmoothAbs.softMax
  exact ⟨by linarith only [h,hx],by linarith only [h,hy]⟩

theorem ActualStationarySmoothAbs.softMin_bounds
    (m : ActualStationarySmoothAbs) (x y : ℝ) : m.softMin x y≤x ∧ m.softMin x y≤y := by
  have h := m.softMax_bounds (-x) (-y)
  unfold ActualStationarySmoothAbs.softMin
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem ActualStationarySmoothAbs.softMax_left_exact
    (m : ActualStationarySmoothAbs) (x y : ℝ) (h : y+1≤x) : m.softMax x y=x := by
  have d : 0≤x-y := by linarith only [h]
  have D : 1≤|x-y| := by rw [abs_of_nonneg d]; linarith only [h]
  unfold ActualStationarySmoothAbs.softMax
  rw [m.exactOutside _ D,abs_of_nonneg d]
  ring

theorem ActualStationarySmoothAbs.softMax_right_exact
    (m : ActualStationarySmoothAbs) (x y : ℝ) (h : x+1≤y) : m.softMax x y=y := by
  have d : x-y≤0 := by linarith only [h]
  have D : 1≤|x-y| := by rw [abs_of_nonpos d]; linarith only [h]
  unfold ActualStationarySmoothAbs.softMax
  rw [m.exactOutside _ D,abs_of_nonpos d]
  ring

theorem ActualStationarySmoothAbs.softMin_left_exact
    (m : ActualStationarySmoothAbs) (x y : ℝ) (h : x+1≤y) : m.softMin x y=x := by
  unfold ActualStationarySmoothAbs.softMin
  rw [m.softMax_left_exact _ _ (show -y+1≤ -x by linarith only [h]),neg_neg]

theorem ActualStationarySmoothAbs.softMax_translate
    (m : ActualStationarySmoothAbs) (t x y : ℝ) : m.softMax (t+x) (t+y)=t+m.softMax x y := by
  unfold ActualStationarySmoothAbs.softMax
  rw [show t+x-(t+y)=x-y by ring]
  ring

theorem ActualStationarySmoothAbs.softMin_translate
    (m : ActualStationarySmoothAbs) (t x y : ℝ) : m.softMin (t+x) (t+y)=t+m.softMin x y := by
  unfold ActualStationarySmoothAbs.softMin
  rw [neg_add,neg_add,m.softMax_translate,neg_add,neg_neg]

def ActualStationarySmoothAbs.matchTime (m : ActualStationarySmoothAbs) (t u a b : ℝ) : ℝ :=
  m.softMax (t+a) (m.softMin u (t+b))

theorem ActualStationarySmoothAbs.matchTime_exact_core
    (m : ActualStationarySmoothAbs) (t u B : ℝ) (h : |u-t|≤B) :
    m.matchTime t u (-B-2) (B+2)=u := by
  have b := abs_le.mp h
  unfold ActualStationarySmoothAbs.matchTime
  rw [m.softMin_left_exact _ _ (by linarith only [b.2]),m.softMax_right_exact _ _]
  linarith only [b.1]

theorem ActualStationarySmoothAbs.matchTime_exact_end
    (m : ActualStationarySmoothAbs) (t u : ℝ) : m.matchTime t u 0 (-2)=t := by
  have b := (m.softMin_bounds u (t+(-2))).2
  unfold ActualStationarySmoothAbs.matchTime
  rw [add_zero,m.softMax_left_exact]
  linarith only [b]

theorem ActualStationarySmoothAbs.matchTime_same_stationary_translation
    (m : ActualStationarySmoothAbs) (s t u a b : ℝ) :
    m.matchTime (s+t) (s+u) a b=s+m.matchTime t u a b := by
  unfold ActualStationarySmoothAbs.matchTime
  rw [add_assoc,add_assoc,m.softMin_translate,m.softMax_translate]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualStationarySmoothAbs.matchTime_exact_core
#print axioms EMClassification.Tod4.ActualStationarySmoothAbs.matchTime_exact_end
#print axioms EMClassification.Tod4.ActualStationarySmoothAbs.matchTime_same_stationary_translation
