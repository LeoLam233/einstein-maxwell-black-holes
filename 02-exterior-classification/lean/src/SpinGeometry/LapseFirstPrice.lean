import C30RSeatSpin.OriginalADMGrowth

/-! Uniform quantitative price for the genuine positive square root:
the transverse phases may grow logarithmically, but their Cartesian
first derivatives cannot spoil the radial leading derivative. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4
noncomputable section

theorem four_actual_scalar_prices_control_the_positive_radial_lapse_jet
    (r l A Q P b a j : ℝ) (dQ dP db da dj c:ℝ)
    (r1:1≤r) (l1:1≤l) (lr:l≤r) (A1:1≤A) (Al:A*l≤r)
    (q0:0≤Q) (p0:0≤P) (qr:r≤2*Q)
    (sq:Q^2=P^2+b^2+a^2+j^2-1)
    (jet:Q*dQ=P*dP+b*db+a*da+j*dj)
    (p:|P-r|≤A*l) (bb:|b|≤A*l) (ab:|a|≤A) (jb:|j|≤A)
    (c1:|c|≤1) (dp:|dP-c|≤A*l/r) (db':|db|≤A*l/r)
    (da':|da|≤A*l/r^2) (dj':|dj|≤A*l/r^2) :
    |Q-r|≤3*A*l ∧ |dQ-c|≤2*(4*A+3*A^2)*l/r := by
  have A0:0≤A:=zero_le_one.trans A1
  have l0:0≤l:=zero_le_one.trans l1
  have rp:0<r:=zero_lt_one.trans_le r1
  have Al0:0≤A*l:=mul_nonneg A0 l0
  have AA:A≤A*l:=by simpa using mul_le_mul_of_nonneg_left l1 A0
  have Al1:1≤A*l:=A1.trans AA
  have b2:b^2≤(A*l)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bb 2
  have a2:a^2≤(A*l)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ab.trans AA) 2
  have j2:j^2≤(A*l)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (jb.trans AA) 2
  have diffsq:(Q-P)^2≤(2*(A*l))^2:=by
    by_cases h:P≤Q
    · nlinarith only [sq,b2,a2,j2,mul_nonneg p0 (sub_nonneg.mpr h),sq_nonneg (A*l)]
    · have qp:Q≤P:=le_of_not_ge h
      have m:(1:ℝ)^2≤(A*l)^2:=pow_le_pow_left₀ zero_le_one Al1 2
      nlinarith only [sq,sq_nonneg a,sq_nonneg b,sq_nonneg j,mul_nonneg q0 (sub_nonneg.mpr qp),m]
  have diff:|Q-P|≤2*(A*l):=by
    calc |Q-P|=Real.sqrt ((Q-P)^2):=(Real.sqrt_sq_eq_abs _).symm
         _≤Real.sqrt ((2*(A*l))^2):=Real.sqrt_le_sqrt diffsq
         _=2*(A*l):=Real.sqrt_sq (by positivity)
  constructor
  · calc |Q-r|=|(Q-P)+(P-r)|:=by ring_nf
         _≤|Q-P|+|P-r|:=abs_add_le _ _
         _≤2*(A*l)+A*l:=add_le_add diff p
         _=3*A*l:=by ring
  · have P2:|P|≤2*r:=by rw [abs_of_nonneg p0];linarith only [(abs_le.mp p).2,Al]
    have pplus:|P*(dP-c)|≤2*A*l:=by
      rw [abs_mul]
      calc |P| * |dP-c|≤(2*r)*(A*l/r):=mul_le_mul P2 dp (abs_nonneg _) (by positivity)
           _=2*A*l:=by field_simp
    have ph:|(P-Q)*c|≤2*A*l:=by
      rw [abs_mul,abs_sub_comm]
      exact (mul_le_mul diff c1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have bc:|b*db|≤A^2*l:=by
      rw [abs_mul]
      calc |b| * |db|≤(A*l)*(A*l/r):=mul_le_mul bb db' (abs_nonneg _) Al0
           _≤A^2*l:=by
             rw [←mul_div_assoc,div_le_iff₀ rp]
             calc (A*l)*(A*l)=A^2*l*l:=by ring
                  _≤A^2*l*r:=mul_le_mul_of_nonneg_left lr (by positivity)
    have trans (v d:ℝ) (v0:|v|≤A) (dv:|d|≤A*l/r^2):|v*d|≤A^2*l:=by
      rw [abs_mul]
      calc |v| * |d|≤A*(A*l/r^2):=mul_le_mul v0 dv (abs_nonneg _) A0
           _≤A^2*l:=by
             rw [←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos rp)]
             have one:(1:ℝ)^2≤r^2:=pow_le_pow_left₀ zero_le_one r1 2
             calc A*(A*l)=A^2*l*1:=by ring
                  _≤A^2*l*r^2:=mul_le_mul_of_nonneg_left (by simpa using one) (by positivity)
    have eq:Q*(dQ-c)=P*(dP-c)+(P-Q)*c+b*db+a*da+j*dj:=by linear_combination jet
    have hsum:|Q*(dQ-c)|≤(4*A+3*A^2)*l:=by
      rw [eq]
      calc _ ≤ |P*(dP-c)|+|(P-Q)*c|+|b*db|+|a*da|+|j*dj|:=by
                calc _ ≤ |P*(dP-c)+(P-Q)*c+b*db+a*da|+|j*dj|:=abs_add_le _ _
                     _ ≤ _:=by
                       have h1:=abs_add_le (P*(dP-c)) ((P-Q)*c)
                       have h2:=abs_add_le (P*(dP-c)+(P-Q)*c) (b*db)
                       have h3:=abs_add_le (P*(dP-c)+(P-Q)*c+b*db) (a*da)
                       linarith only [h1,h2,h3]
           _≤(4*A+3*A^2)*l:=by linarith only [pplus,ph,bc,trans a da ab da',trans j dj jb dj']
    rw [abs_mul,abs_of_nonneg q0] at hsum
    apply (le_div_iff₀ rp).2
    calc |dQ-c| * r≤|dQ-c| * (2*Q):=mul_le_mul_of_nonneg_left qr (abs_nonneg _)
         _=2*(Q* |dQ-c|):=by ring
         _≤2*((4*A+3*A^2)*l):=by linarith only [hsum]
         _=2*(4*A+3*A^2)*l:=by ring

#print axioms four_actual_scalar_prices_control_the_positive_radial_lapse_jet
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin