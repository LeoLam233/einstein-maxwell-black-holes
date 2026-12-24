import TOD2_MP_PUNCTURE_CHORDS_R3
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Physical optical speed and puncture protection for the MP
realization. All distances are those in the original model H. -/
namespace EMClassification
open scoped BigOperators
noncomputable section
set_option maxRecDepth 3700
set_option maxHeartbeats 2600000

def normMPEuclidean (v : Spatial) : ℝ := Real.sqrt (spatialDot v v)

theorem norm_mp_dot_nonnegative (v : Spatial) : 0≤spatialDot v v := by
  unfold spatialDot
  exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))

theorem norm_mp_norm_squares (v : Spatial) : (normMPEuclidean v)^2=spatialDot v v :=
  Real.sq_sqrt (norm_mp_dot_nonnegative v)

theorem norm_mp_norm_positive_of_ne_zero {v : Spatial} (nv : v≠0) : 0<normMPEuclidean v := by
  have H : 0<spatialDot v v := by
    by_contra! nh
    apply nv
    funext i
    have H : v i*v i≤spatialDot v v := Finset.single_le_sum (f:=fun j:Fin 3=>v j*v j) (fun j _=>mul_self_nonneg (v j)) (Finset.mem_univ i)
    exact (mul_eq_zero.mp ((H.trans nh).antisymm (mul_self_nonneg _))).elim id id
  exact Real.sqrt_pos.mpr H

theorem norm_mp_static_optical_speed {k : ℕ} (p : MPCenters k) (q : ℝ×p.Exterior)
    (v : ℝ×Spatial) (causal : p.metric q v v≤0)
    (future : p.metric q v (1,0)<0) :
    0<v.1 ∧ (p.H q.2)^2*normMPEuclidean v.2≤v.1 := by
  let H := p.H q.2
  let w := normMPEuclidean v.2
  have Hp : 0<H := zero_lt_one.trans_le (norm_mp_actual_harmonic_margin p q.2).1
  have hz : H^(-2:ℤ)=(H^2)⁻¹ := by norm_num [zpow_neg]
  change -(H^(-2:ℤ))*v.1*v.1+H^2*spatialDot v.2 v.2≤0 at causal
  change -(H^(-2:ℤ))*v.1*1+H^2*spatialDot v.2 0<0 at future
  have z : spatialDot v.2 0=0 := by simp [spatialDot]
  rw [hz,z,mul_zero,add_zero,mul_one,neg_mul] at future
  have tp : 0<v.1 := by
    by_contra! n
    have A := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg H)) n
    linarith only [A,future]
  refine ⟨tp,?_⟩
  rw [hz,←norm_mp_norm_squares v.2] at causal
  change -(H^2)⁻¹*v.1*v.1+H^2*w^2≤0 at causal
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg H) causal
  have Hq : H^2*(H^2)⁻¹=1 := mul_inv_cancel₀ (sq_pos_of_pos Hp).ne'
  have Q₀ : H^2*(-(H^2)⁻¹*v.1*v.1+H^2*w^2)=(H^2*w)^2-(v.1)^2 := by
    calc
      _ = -(H^2*(H^2)⁻¹)*(v.1)^2+(H^2*w)^2 := by ring
      _ = _ := by rw [Hq]; ring
  have sqr : (H^2*w)^2≤(v.1)^2 := sub_nonpos.mp (Q₀ ▸ h)
  change H^2*w≤v.1
  have w0 : 0≤w := Real.sqrt_nonneg _
  by_contra! n
  have Q := mul_pos (sub_pos.mpr n) (add_pos_of_pos_of_nonneg tp (mul_nonneg (sq_nonneg H) w0))
  nlinarith only [sqr,Q]

theorem norm_mp_center_inverse_speed_price {k : ℕ} (p : MPCenters k) (q : ℝ×p.Exterior)
    (v : ℝ×Spatial) (causal : p.metric q v v≤0) (future : p.metric q v (1,0)<0) (i : Fin k) :
    normMPEuclidean v.2 / (normMPEuclidean (q.2.val-p.center i))^2≤v.1/(p.mass i)^2 := by
  obtain ⟨_,speed⟩ := norm_mp_static_optical_speed p q v causal future
  let r := normMPEuclidean (q.2.val-p.center i)
  have rp : 0<r := norm_mp_norm_positive_of_ne_zero (sub_ne_zero.mpr (q.2.property i))
  have h : p.mass i/r≤p.H q.2 := (norm_mp_actual_harmonic_margin p q.2).2 i
  have m := p.mass_pos i
  have rpow : (p.mass i)^2/r^2≤(p.H q.2)^2 := by
    rw [←div_pow]
    exact pow_le_pow_left₀ (div_nonneg m.le rp.le) h _
  have w : 0≤normMPEuclidean v.2 := Real.sqrt_nonneg _
  have P := (mul_le_mul_of_nonneg_right rpow w).trans speed
  apply (le_div_iff₀ (sq_pos_of_pos m)).2
  calc
    _ = ((p.mass i)^2/r^2)*normMPEuclidean v.2 := by change normMPEuclidean v.2/r^2*(p.mass i)^2=_; ring
    _ ≤ _ := P

end
end EMClassification
#print axioms EMClassification.norm_mp_static_optical_speed
#print axioms EMClassification.norm_mp_center_inverse_speed_price
