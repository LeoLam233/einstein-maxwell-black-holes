import TOD2_NORM_ADAPTED_LORENTZ_MODEL_R3

open scoped BigOperators
namespace EMClassification
noncomputable section

def horizonScreenDot (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i * y i

/-- An explicit orthonormal screen perpendicular to a unit spatial
boost axis, including the polar-axis exception. -/
theorem horizon_spatial_screen_frame (m : Fin 3 → ℝ)
    (hm : horizonScreenDot m m = 1) :
    ∃ u v : Fin 3 → ℝ, horizonScreenDot m u = 0 ∧ horizonScreenDot m v = 0 ∧
      horizonScreenDot u u = 1 ∧ horizonScreenDot v v = 1 ∧ horizonScreenDot u v = 0 := by
  let x := m 0
  let y := m 1
  let z := m 2
  have hm' : x*x+y*y+z*z=1 := by
    simpa only [horizonScreenDot,Fin.sum_univ_three,add_assoc,x,y,z] using hm
  by_cases h : 0 < x*x+y*y
  · let s := Real.sqrt (x*x+y*y)
    have hp : 0 < s := Real.sqrt_pos.mpr h
    have hSq : s*s=x*x+y*y := by simpa only [pow_two] using Real.sq_sqrt h.le
    refine ⟨![-y/s,x/s,0],![-z*x/s,-z*y/s,s],?_,?_,?_,?_,?_⟩
    · simp [horizonScreenDot,Fin.sum_univ_three]
      field_simp [hp.ne']
      ring
    · simp [horizonScreenDot,Fin.sum_univ_three]
      field_simp [hp.ne']
      linear_combination z*hSq
    · simp [horizonScreenDot,Fin.sum_univ_three]
      field_simp [hp.ne']
      nlinarith only [hSq]
    · simp [horizonScreenDot,Fin.sum_univ_three]
      field_simp [hp.ne']
      linear_combination (-z^2)*hSq + s^2*hm' + s^2*hSq
    · simp [horizonScreenDot,Fin.sum_univ_three]
      field_simp [hp.ne']
      ring
  · have hx : x = 0 := by nlinarith only [le_of_not_gt h,sq_nonneg y]
    have hy : y = 0 := by nlinarith only [le_of_not_gt h,sq_nonneg x]
    refine ⟨![1,0,0],![0,1,0],?_,?_,?_,?_,?_⟩
    · simpa [horizonScreenDot,Fin.sum_univ_three,x] using hx
    · simpa [horizonScreenDot,Fin.sum_univ_three,y] using hy
    · norm_num [horizonScreenDot,Fin.sum_univ_three]
    · norm_num [horizonScreenDot,Fin.sum_univ_three]
    · norm_num [horizonScreenDot,Fin.sum_univ_three]

end
end EMClassification
#print axioms EMClassification.horizon_spatial_screen_frame

