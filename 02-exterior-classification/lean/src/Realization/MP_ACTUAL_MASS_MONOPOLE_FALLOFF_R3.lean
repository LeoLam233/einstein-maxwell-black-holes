import TOD2_REALIZATION_MP_ACTUAL_HARMONIC_FIRST_R2

/-! The exact same finite MP harmonic potential has the
monopole coefficient ∑ m at the original infinity.
The estimate uses the original Euclidean spatial
quadratic form, not the auxiliary Pi topology norm. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4670
set_option maxHeartbeats 3950000

def mpActualCenterPrice (c:Spatial) : ℝ := 2*(∑i:Fin 3,|c i|)+(∑i:Fin 3,(c i)^2)

theorem norm_MP_actual_center_price_nonnegative (c:Spatial) : 0≤mpActualCenterPrice c := by
  unfold mpActualCenterPrice
  positivity

theorem norm_MP_actual_radial_dot_center_comparison
    (c x:Spatial)
    (large:max 1 (2*mpActualCenterPrice c)≤mpActualAmbientRadius 0 x) :
    let R := mpActualAmbientRadius 0 x
    let A := mpActualCenterPrice c
    let ρ := mpActualAmbientRadius c x
    R/2≤ρ ∧ |ρ-R|≤A ∧ ∀i:Fin 3,|x i|≤R := by
  intro R A ρ
  have R1 : 1≤R := (le_max_left _ _).trans large
  have R0 : 0<R := zero_lt_one.trans_le R1
  have A0 : 0≤A := norm_MP_actual_center_price_nonnegative c
  have H : 2*A≤R := (le_max_right _ _).trans large
  have r0 : 0≤ρ := Real.sqrt_nonneg _
  have Rsq : R^2=∑i:Fin 3,(x i)^2 := by
    unfold R mpActualAmbientRadius
    have q : 0≤spatialDot (x-0) (x-0) := by unfold spatialDot; exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    rw [Real.sq_sqrt q,sub_zero]
    simp [spatialDot,pow_two]
  have rsq : ρ^2=∑i:Fin 3,(x i-c i)^2 := by
    unfold ρ mpActualAmbientRadius
    have q : 0≤spatialDot (x-c) (x-c) := by unfold spatialDot; exact Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    rw [Real.sq_sqrt q]
    simp [spatialDot,pow_two]
  have coord (i:Fin 3) : |x i|≤R := by
    have e := (Finset.single_le_sum (fun j (_:j∈Finset.univ)=>sq_nonneg (x j)) (Finset.mem_univ i))
    rw [←Rsq] at e
    nlinarith only [e,sq_abs (x i),abs_nonneg (x i),R0]
  have delta : ρ^2-R^2=∑i:Fin 3,(-2*x i*c i+(c i)^2) := by
    rw [rsq,Rsq,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>by ring
  have small : |ρ^2-R^2|≤A*R := by
    rw [delta]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑i:Fin 3,(2*|c i|+(c i)^2)*R := Finset.sum_le_sum fun i _=>by
        refine (abs_add_le (-2*x i*c i) ((c i)^2)).trans ?_
        rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
          abs_of_nonneg (sq_nonneg (c i))]
        have q := mul_le_mul_of_nonneg_right (coord i) (abs_nonneg (c i))
        have w := mul_le_mul_of_nonneg_left R1 (sq_nonneg (c i))
        nlinarith only [q,w]
      _=A*R := by unfold A mpActualCenterPrice;simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,add_mul,mul_assoc]
  have hR := mul_le_mul_of_nonneg_right H R0.le
  have sq : R^2/2≤ρ^2 := by nlinarith only [hR,(abs_le.mp small).1]
  have lo : R/2≤ρ := by nlinarith only [sq,r0,R0]
  have diff : |ρ-R|≤A := by
    have e : |ρ-R| * (ρ+R)=|ρ^2-R^2| := by rw [←abs_of_nonneg (add_nonneg r0 R0.le),←abs_mul]; congr 1;ring
    have h : (|ρ-R|)*R≤A*R := calc
      _≤|ρ-R| * (ρ+R) := mul_le_mul_of_nonneg_left (by linarith only [r0]) (abs_nonneg _)
      _=_ := e
      _≤_ := small
    exact (mul_le_mul_iff_left₀ R0).mp h
  exact ⟨lo,diff,coord⟩

theorem MPCenters.actualMP_mass_monopole_uniform_error
    {k:ℕ} (P:MPCenters k) (x:Spatial)
    (large:∀i:Fin k,max 1 (2*mpActualCenterPrice (P.center i))≤mpActualAmbientRadius 0 x)
    (r1:1≤mpActualAmbientRadius 0 x) :
    let R := mpActualAmbientRadius 0 x
    |P.actualMPAmbientH x-(1+(∑i:Fin k,P.mass i)/R)|≤
      2*(∑i:Fin k,P.mass i*mpActualCenterPrice (P.center i))/R^2 := by
  intro R
  have r0 : 0<R := zero_lt_one.trans_le r1
  have cost (i:Fin k) : |P.mass i/mpActualAmbientRadius (P.center i) x-P.mass i/R|≤
      2*(P.mass i*mpActualCenterPrice (P.center i))/R^2 := by
    let ρ := mpActualAmbientRadius (P.center i) x
    let a := mpActualCenterPrice (P.center i)
    let m := P.mass i
    obtain ⟨h,d,_⟩ := norm_MP_actual_radial_dot_center_comparison (P.center i) x (large i)
    have p : 0<ρ := (half_pos r0).trans_le h
    change |m/ρ-m/R|≤2*(m*a)/R^2
    have e : m/ρ-m/R=m*(R-ρ)/(ρ*R) := by field_simp [p.ne',r0.ne']
    rw [e,abs_div,abs_mul,abs_of_nonneg (mul_nonneg p.le r0.le),abs_of_pos (P.mass_pos i),abs_sub_comm]
    have eM : m*|ρ-R|≤m*a := mul_le_mul_of_nonneg_left d (P.mass_pos i).le
    have eD : R^2/2≤ρ*R := by nlinarith only [mul_le_mul_of_nonneg_right h r0.le]
    calc
      _≤m*a/(ρ*R) := div_le_div_of_nonneg_right eM (mul_nonneg p.le r0.le)
      _≤m*a/(R^2/2) := div_le_div_of_nonneg_left
        (mul_nonneg (P.mass_pos i).le (norm_MP_actual_center_price_nonnegative _)) (by positivity) eD
      _=_ := by ring
  unfold actualMPAmbientH
  rw [show (∑i:Fin k,P.mass i)/R=∑i:Fin k,P.mass i/R by rw [Finset.sum_div],
    add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>cost i)).trans_eq ?_)
  rw [←Finset.sum_div,←Finset.mul_sum]

end
end EMClassification
#print axioms EMClassification.norm_MP_actual_radial_dot_center_comparison
#print axioms EMClassification.MPCenters.actualMP_mass_monopole_uniform_error
