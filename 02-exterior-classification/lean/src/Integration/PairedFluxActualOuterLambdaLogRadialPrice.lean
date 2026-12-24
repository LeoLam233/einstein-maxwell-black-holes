import integration_tod3.PairedFluxActualOuterSameUnitPCRate
import integration_tod3.PairedFluxActualStrongOuterLambdaDifferential
import integration_tod3.SpinActualMarkedGrowingRayAnnulus

/-! On the same normalized outer chart the Ernst square yields the
quantitative radial d log Λ rate. The argument only needs the original
zero/first log jets and exactly the actual positive Λ root. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

theorem actual_outer_sqrt_ernst_same_log_radial_price
    (r l A Λ P b a j : ℝ) (x : Ix3→ℝ) (L' P' b' a' j' : Ix3→ℝ)
    (r₀ : 0<r) (l₁ : 1≤l) (lr : l≤r) (A₁ : 1≤A)
    (L₀ : r/2≤Λ) (P₀ : r/2≤P)
    (sq : Λ^2=P^2+b^2+a^2+j^2-1)
    (dif : ∀ i,Λ*L' i=P*P' i+b*b' i+a*a' i+j*j' i)
    (xn : ∀ i,|x i|≤1) (xnorm : ∑ i,(x i)^2=1)
    (Pval : |P-r|≤A*l) (bval : |b|≤A*l) (aval : |a|≤A) (jval : |j|≤A)
    (Pjet : ∀ i,|P' i-x i|≤A*l/r) (bjet : ∀ i,|b' i|≤A*l/r)
    (ajet : ∀ i,|a' i|≤A*l/r^2) (jjet : ∀ i,|j' i|≤A*l/r^2) :
    let H := 1+8*A^2
    let D := 2+6*H
    |Λ-P|≤4*A^2*l^2/r ∧ |Λ-r|≤(4*A^2+A)*l ∧
    (∀ i,|L' i-x i|≤(H*A+14*A^2)*l/r) ∧
    |(r/Λ)*(∑ i,x i*L' i)-1|≤(6*(H*A+14*A^2)+D)*l/r := by
  intro H D
  have Lp : 0<Λ := (half_pos r₀).trans_le L₀
  have Pp : 0<P := (half_pos r₀).trans_le P₀
  have l0 : 0≤l := zero_le_one.trans l₁
  have A0 : 0≤A := zero_le_one.trans A₁
  have r1 : 1≤r := l₁.trans lr
  have poly : l^2≤l*r := by nlinarith only [mul_nonneg l0 (sub_nonneg.mpr lr)]
  have pol2 : l^2≤r^2 := pow_le_pow_left₀ l0 lr 2
  have As : 1≤A^2 := by nlinarith only [sq_nonneg (A-1),A₁]
  have ls : 1≤l^2 := by nlinarith only [sq_nonneg (l-1),l₁]
  have als : A^2≤A^2*l^2 := by nlinarith only [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr ls)]
  have u (z T : ℝ) (_V : 0≤T) (J : |z|≤T) : |z^2|≤T^2 := by
    rw [abs_of_nonneg (sq_nonneg z),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) J 2
  have M : |Λ-P|≤4*A^2*l^2/r := by
    have E : (Λ-P)*(Λ+P)=b^2+a^2+j^2-1 := by nlinarith only [sq]
    have EP := congrArg abs E
    rw [abs_mul,abs_of_pos (add_pos Lp Pp)] at EP
    have Q := abs_sub (b^2+a^2+j^2) 1
    rw [abs_one] at Q
    have Q' := abs_add_le (b^2+a^2) (j^2)
    have Q'' := abs_add_le (b^2) (a^2)
    have R : |Λ-P| * (Λ+P)≤4*A^2*l^2 := by
      nlinarith only [EP,Q,Q',Q'',u b (A*l) (mul_nonneg A0 l0) bval,
        u a A A0 aval,u j A A0 jval,als,As]
    apply (le_div_iff₀ r₀).mpr
    exact (mul_le_mul_of_nonneg_left (by linarith only [L₀,P₀] : r≤Λ+P)
      (abs_nonneg _)).trans R
  have M' : |Λ-P|≤4*A^2*l := by
    refine M.trans ((div_le_iff₀ r₀).mpr ?_)
    nlinarith only [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr poly)]
  have L : |Λ-r|≤(4*A^2+A)*l := by
    rw [show Λ-r=(Λ-P)+(P-r) by ring]
    exact (abs_add_le _ _).trans ((add_le_add M' Pval).trans_eq (by ring))
  have l_inv {k : ℝ} (kn : 0≤k) : k/Λ≤2*k/r := by
    apply (div_le_iff₀ Lp).mpr
    have Q := mul_le_mul_of_nonneg_left (show r≤2*Λ by linarith only [L₀]) kn
    calc
      k≤(k*(2*Λ))/r := (le_div_iff₀ r₀).2 Q
      _=2*k/r*Λ := by ring
  have PA : |P/Λ|≤H := by
    rw [show P/Λ=1+(P-Λ)/Λ by field_simp [Lp.ne']; ring]
    have E := abs_add_le (1:ℝ) ((P-Λ)/Λ)
    rw [abs_one,abs_div,abs_of_pos Lp,abs_sub_comm P Λ] at E
    refine E.trans ?_
    have J := (l_inv (abs_nonneg (Λ-P))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left M (by norm_num : (0:ℝ)≤2)) r₀.le)
    have T : 2*(4*A^2*l^2/r)/r≤8*A^2 := by
      apply (div_le_iff₀ r₀).mpr
      have I : 4*A^2*l^2/r≤4*A^2*r := (div_le_iff₀ r₀).2
        (by nlinarith only [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr pol2)])
      linarith only [I]
    unfold H
    linarith only [J,T]
  have rem (i : Ix3) : |L' i-x i|≤(H*A+14*A^2)*l/r := by
    have split : L' i-x i=
        (P/Λ)*(P' i-x i)+((P-Λ)*x i+b*b' i+a*a' i+j*j' i)/Λ := by
      field_simp [Lp.ne']
      linarith only [dif i]
    rw [split]
    have B₁ : |(P/Λ)*(P' i-x i)|≤H*(A*l/r) := by
      rw [abs_mul]
      exact mul_le_mul PA (Pjet i) (abs_nonneg _) (by unfold H; positivity)
    have B₂ : |(P-Λ)*x i|≤4*A^2*l := by
      rw [abs_mul,abs_sub_comm P Λ]
      exact (mul_le_of_le_one_right (abs_nonneg _) (xn i)).trans M'
    have B₃ : |b*b' i|≤A^2*l := by
      rw [abs_mul]
      refine (mul_le_mul bval (bjet i) (abs_nonneg _) (mul_nonneg A0 l0)).trans ?_
      have B : A*l/r≤A := (div_le_iff₀ r₀).mpr (mul_le_mul_of_nonneg_left lr A0)
      exact (mul_le_mul_of_nonneg_left B (mul_nonneg A0 l0)).trans_eq (by ring)
    have S : 1≤r^2 := by nlinarith only [sq_nonneg (r-1),r1]
    have B₄ (c d : ℝ) (h : |c|≤A) (q : |d|≤A*l/r^2) : |c*d|≤A^2*l := by
      rw [abs_mul]
      refine (mul_le_mul h q (abs_nonneg _) A0).trans ?_
      rw [←mul_div_assoc,show A*(A*l)=A^2*l by ring]
      exact (div_le_iff₀ (sq_pos_of_pos r₀)).mpr
        (by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg A) l0) (sub_nonneg.mpr S)])
    have B₅ : |(P-Λ)*x i+b*b' i+a*a' i+j*j' i|≤7*A^2*l := by
      have N := abs_add_le ((P-Λ)*x i+b*b' i+a*a' i) (j*j' i)
      have O := abs_add_le ((P-Λ)*x i+b*b' i) (a*a' i)
      have T := abs_add_le ((P-Λ)*x i) (b*b' i)
      nlinarith only [N,O,T,B₂,B₃,B₄ a (a' i) aval (ajet i),B₄ j (j' i) jval (jjet i)]
    have B₆ : |((P-Λ)*x i+b*b' i+a*a' i+j*j' i)/Λ|≤14*A^2*l/r := by
      rw [abs_div,abs_of_pos Lp]
      refine (l_inv (abs_nonneg _)).trans ?_
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B₅ (by norm_num : (0:ℝ)≤2))
        r₀.le).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add B₁ B₆).trans_eq (by ring))
  refine ⟨M,L,rem,?_⟩
  have U : |r/Λ|≤2 := by
    rw [abs_of_pos (div_pos r₀ Lp)]
    exact (div_le_iff₀ Lp).mpr (by linarith only [L₀])
  have V : |r/Λ-1|≤D*l/r := by
    rw [show r/Λ-1=(r-Λ)/Λ by field_simp [Lp.ne'],abs_div,abs_of_pos Lp,abs_sub_comm r Λ]
    have Z := mul_le_mul_of_nonneg_left L (show (0:ℝ)≤2 by norm_num)
    have Y : 2*((4*A^2+A)*l)≤D*l := by
      unfold D H
      have N : A≤A^2 := by nlinarith only [mul_nonneg A0 (sub_nonneg.mpr A₁)]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (show 2*(4*A^2+A)≤2+6*(1+8*A^2) by linarith only [As,N]) l0
    exact (l_inv (abs_nonneg _)).trans (div_le_div_of_nonneg_right (Z.trans Y) r₀.le)
  have E : (∑ i,x i*L' i)-1=∑ i,x i*(L' i-x i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,←pow_two,xnorm]
  have Q : |(∑ i,x i*L' i)-1|≤3*((H*A+14*A^2)*l/r) := by
    rw [E]
    calc
      _≤∑ i : Ix3,|x i*(L' i-x i)| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _i : Ix3,(H*A+14*A^2)*l/r := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (xn i)).trans (rem i)
      _=_ := by simp [Finset.sum_const,nsmul_eq_mul]
  rw [show r/Λ*(∑ i,x i*L' i)-1=(r/Λ)*((∑ i,x i*L' i)-1)+(r/Λ-1) by ring]
  have T : |(r/Λ)*((∑ i,x i*L' i)-1)|≤2*(3*((H*A+14*A^2)*l/r)) := by
    rw [abs_mul]
    exact mul_le_mul U Q (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add T V).trans_eq (by ring))

#print axioms actual_outer_sqrt_ernst_same_log_radial_price
end
end EMClassification.Tod3.SpinEnd
