import TOD6_HORIZON_PHYSICAL_CUBE_MEAN_R2
import Mathlib.Analysis.Normed.Lp.PiLp

open Set Metric MeasureTheory
namespace EMClassification
open Tod3.SpinCompactness
noncomputable section

def horizonCenteredPhysicalCube (h : ℝ) : Set SpaceModel :=
  actualSpaceCubeEquiv ⁻¹' cubeCell (-h/2) (-h/2) (-h/2) h

theorem horizon_centered_physical_cube_ball_bounds {h : ℝ} (hh : 0 < h) :
    ball (0 : SpaceModel) (h/2) ⊆ horizonCenteredPhysicalCube h ∧
      horizonCenteredPhysicalCube h ⊆ closedBall (0 : SpaceModel) h := by
  constructor
  · intro x hx
    have hxN : ‖x‖ < h/2 := by simpa only [mem_ball,dist_zero_right] using hx
    have hRead (i : Fin 3) : |x i| < h/2 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans_lt hxN
    change actualSpaceCubeEquiv x ∈ cubeCell _ _ _ _
    rw [actual_spaceCubeEquiv_read]
    change ((x 0,x 1),x 2) ∈ (Ioc (-h/2) (-h/2+h) ×ˢ Ioc (-h/2) (-h/2+h)) ×ˢ Ioc (-h/2) (-h/2+h)
    have hI (i : Fin 3) : x i ∈ Ioc (-h/2) (-h/2+h) := by
      obtain ⟨ha,hb⟩ := abs_lt.mp (hRead i)
      exact ⟨by linarith,by linarith⟩
    exact ⟨⟨hI 0,hI 1⟩,hI 2⟩
  · intro x hx
    have hx' : actualSpaceCubeEquiv x ∈ cubeCell (-h/2) (-h/2) (-h/2) h := hx
    rw [actual_spaceCubeEquiv_read] at hx'
    have hP : ∀ i : Fin 3, |x i| ≤ h/2 := by
      intro i
      have hI : x i ∈ Ioc (-h/2) (-h/2+h) := by
        fin_cases i
        · exact hx'.1.1
        · exact hx'.1.2
        · exact hx'.2
      exact abs_le.mpr ⟨by linarith only [hI.1],by linarith only [hI.2]⟩
    have hS (i : Fin 3) : ‖x i‖^2 ≤ (h/2)^2 := by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hP i) _
    have hN := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    have hB := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hS i)
    simp only [Fin.sum_univ_three] at hB
    rw [mem_closedBall,dist_zero_right]
    simp only [Fin.sum_univ_three] at hN
    apply le_of_sq_le_sq _ hh.le
    nlinarith only [hN,hB,sq_nonneg h]

end
end EMClassification
#print axioms EMClassification.horizon_centered_physical_cube_ball_bounds