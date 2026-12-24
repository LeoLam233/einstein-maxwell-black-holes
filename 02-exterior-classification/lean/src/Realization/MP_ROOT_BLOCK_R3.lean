import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace EMClassification
noncomputable section

/-- The radial/time bilinear block of the analytic MP metric at an
actual horizon root. The angular block remains m² times the sphere
metric and is orthogonal to this block. -/
def mpRootRadialTime (ε m h : ℝ) (u v : ℝ × ℝ) : ℝ :=
  ε*(u.1*v.2+u.2*v.1)+4*m*h*u.2*v.2

/-- The metric dual of α dw + β dr at a root, for either signed
extension. This also proves nonsingularity of the radial block. -/
theorem mpRoot_radialTime_dual (ε m h α β : ℝ) (hε : ε^2 = 1) (v : ℝ × ℝ) :
    mpRootRadialTime ε m h (ε*β-4*m*h*α, ε*α) v = α*v.1+β*v.2 := by
  unfold mpRootRadialTime
  dsimp
  calc
    ε * ((ε * β - 4 * m * h * α) * v.2 + ε * α * v.1) +
        4 * m * h * (ε * α) * v.2 = ε^2*(α*v.1+β*v.2) := by ring
    _ = _ := by rw [hε,one_mul]

theorem mpRoot_radialTime_gradientR (ε m h : ℝ) (hε : ε^2 = 1) (v : ℝ × ℝ) :
    mpRootRadialTime ε m h (ε,0) v = v.2 := by
  simpa using mpRoot_radialTime_dual ε m h 0 1 hε v

theorem mpRoot_radialTime_crossing_timelike (ε m h C : ℝ) (hε : ε^2 = 1)
    (hm : 0 < m) (hC : 2*m*|h| < C) :
    mpRootRadialTime ε m h (C,-ε) (C,-ε) < 0 := by
  have hv : mpRootRadialTime ε m h (C,-ε) (C,-ε) = -2*C+4*m*h := by
    unfold mpRootRadialTime
    dsimp
    calc
      _ = ε^2*(-2*C+4*m*h) := by ring
      _ = _ := by rw [hε,one_mul]
  have ha := mul_le_mul_of_nonneg_left (le_abs_self h) hm.le
  rw [hv]
  linarith

theorem mpRoot_radialTime_temporal (ε m h C : ℝ)
    (hε : ε^2 = 1) (hm : 0 < m) (hC : 2*m*|h| < C) :
    (ε*(-ε*C)-4*m*h)*1+(-ε*C)*ε < 0 := by
  have hv : (ε*(-ε*C)-4*m*h)*1+(-ε*C)*ε = -2*C-4*m*h := by
    calc
      _ = -2*ε^2*C-4*m*h := by ring
      _ = _ := by rw [hε]; ring
  have ha := mul_le_mul_of_nonneg_left (neg_abs_le h) hm.le
  rw [hv]
  linarith

end
end EMClassification
#print axioms EMClassification.mpRoot_radialTime_dual
#print axioms EMClassification.mpRoot_radialTime_gradientR
#print axioms EMClassification.mpRoot_radialTime_crossing_timelike
#print axioms EMClassification.mpRoot_radialTime_temporal
