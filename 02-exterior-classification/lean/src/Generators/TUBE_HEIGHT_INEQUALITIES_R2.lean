import TOD6_HORIZON_GENERATOR_AFFINE_TUBE_RESCALING

namespace EMClassification
noncomputable section

theorem horizon_generator_tube_timelike_height_bound
    (a amin amax C d u du v E B Q : ℝ)
    (hmin : 0 < amin) (ha0 : amin ≤ a) (ha1 : a ≤ amax)
    (hC : 0 ≤ C) (hd : 0 < d)
    (hE : -C*u^2 ≤ E) (hB : -C*u*v ≤ B) (hQ : d*v^2 ≤ Q)
    (hTime : 2*a*du+E+2*B+Q < 0) :
    du ≤ ((C+C^2/(d/2))/(2*amin))*u^2 - (d/(4*amax))*v^2 := by
  have ha : 0 < a := hmin.trans_le ha0
  have hamax : 0 < amax := ha.trans_le ha1
  have hd2 : 0 < d/2 := by linarith
  have he : (d/2)*((d/2)*v^2+(C^2/(d/2))*u^2-2*C*u*v) = ((d/2)*v-C*u)^2 := by
    field_simp
    ring
  have hP : 0 ≤ (d/2)*((d/2)*v^2+(C^2/(d/2))*u^2-2*C*u*v) := by
    rw [he]
    exact sq_nonneg _
  have hY : 2*C*u*v ≤ (d/2)*v^2+(C^2/(d/2))*u^2 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hP hd2)
  let A := (C+C^2/(d/2))*u^2
  let D := (d/2)*v^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := mul_nonneg hd2.le (sq_nonneg _)
  have hRaw : 2*a*du ≤ A-D := by
    dsimp [A,D]
    nlinarith only [hE,hB,hQ,hTime,hY]
  calc
    du ≤ (A-D)/(2*a) := (le_div_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith only [hRaw])
    _ = A/(2*a)-D/(2*a) := sub_div _ _ _
    _ ≤ A/(2*amin)-D/(2*amax) := sub_le_sub
      (div_le_div_of_nonneg_left hA (by positivity) (by linarith))
      (div_le_div_of_nonneg_left hD (by positivity) (by linarith))
    _ = _ := by
      dsimp [A,D]
      field_simp
      ring

theorem horizon_generator_tube_spacelike_slice_height_bound
    (a amin C u du E : ℝ) (hmin : 0 < amin) (ha : amin ≤ a)
    (hC : 0 ≤ C) (hE : E ≤ C*u^2) (hSpace : 0 < 2*a*du+E) :
    -(C/(2*amin))*u^2 ≤ du := by
  have ha' : 0 < a := hmin.trans_le ha
  have h0 : -(C*u^2) ≤ 2*a*du := by linarith
  calc
    _ = -(C*u^2/(2*amin)) := by ring
    _ ≤ -(C*u^2/(2*a)) := neg_le_neg
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    _ = -(C*u^2)/(2*a) := (neg_div _ _).symm
    _ ≤ du := (div_le_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith only [h0])

end
end EMClassification
#print axioms EMClassification.horizon_generator_tube_timelike_height_bound
#print axioms EMClassification.horizon_generator_tube_spacelike_slice_height_bound
