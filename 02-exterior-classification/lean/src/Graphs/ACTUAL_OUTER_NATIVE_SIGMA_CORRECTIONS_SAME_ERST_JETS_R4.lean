import TOD2_NORM_SPATIAL_CHRISTOFFEL
import Mathlib.Analysis.Calculus.FDeriv.Mul

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- True derivatives of the two distinct corrections to P₂.
The charged complex ratio is retained as the same two real rows. -/
theorem actualOuter_native_sigma_corrections_read_same_Ernst_jets
    (b c d : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (bD : DifferentiableAt ℝ b x) (cD : DifferentiableAt ℝ c x)
    (dD : DifferentiableAt ℝ d x) :
    let D := fun f=>normCutSpatialPartial f x i
    let B := fun y=>b y^2+c y^2+d y^2-1
    let J := fun y=>1-(c y^2+d y^2)/2
    DifferentiableAt ℝ B x ∧ DifferentiableAt ℝ J x ∧
    D B=2*(b x*D b+c x*D c+d x*D d) ∧
    D J= -(c x*D c+d x*D d) := by
  intro D B J
  have D2 (f : SpaceModel→ℝ) (F : DifferentiableAt ℝ f x) :=
    F.hasFDerivAt.pow 2
  have hB := (((D2 b bD).add (D2 c cD)).add (D2 d dD)).sub_const 1
  have hJ := (hasFDerivAt_const (x:=x) (c:=(1:ℝ))).sub
    (((D2 c cD).add (D2 d dD)).const_mul (1/2:ℝ))
  have Jg := hJ.congr_of_eventuallyEq (f₁:=J) (Eventually.of_forall (fun y=>by
    change 1-(c y^2+d y^2)/2=1-(1/2)*(c y^2+d y^2)
    ring))
  refine ⟨hB.differentiableAt,Jg.differentiableAt,?_,?_⟩
  · change (fderiv ℝ B x) (endUnitAxis i)=_
    have h : HasFDerivAt B _ x := hB
    rw [h.fderiv]
    simp only [D,normCutSpatialPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      nsmul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 by norm_num,pow_one]
    ring
  · change (fderiv ℝ J x) (endUnitAxis i)=_
    rw [Jg.fderiv]
    simp only [D,normCutSpatialPartial,_root_.add_apply,_root_.sub_apply,_root_.smul_apply,
      smul_eq_mul,zero_apply,nsmul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 by norm_num,pow_one]
    ring

/-- A log-weight that is allowed for the same scalar twist and
ratio is enough for the corrections. No uniform bound is imposed
on the uncorrected imaginary component b. -/
theorem actualOuter_native_sigma_corrections_have_true_log_first_jet_price
    (r W A b c d db dc dd : ℝ)
    (r1 : 1≤r) (W1 : 1≤W) (A1 : 1≤A)
    (bB : |b|≤A*W) (cB : |c|≤A) (dB : |d|≤A)
    (jb : |db|≤A*W/r) (jc : |dc|≤A*W/r^2) (jd : |dd|≤A*W/r^2) :
    |b^2+c^2+d^2-1|≤4*A^2*W^2 ∧
    |1-(c^2+d^2)/2|≤2*A^2 ∧
    |2*(b*db+c*dc+d*dd)|≤6*A^2*W^2/r ∧
    |-(c*dc+d*dd)|≤2*A^2*W/r^2 := by
  have rp : 0<r := zero_lt_one.trans_le r1
  have wp : 0<W := zero_lt_one.trans_le W1
  have ap : 0<A := zero_lt_one.trans_le A1
  have A2 : 1≤A^2 := by nlinarith only [A1,mul_nonneg (sub_nonneg.mpr A1) ap.le]
  have W2 : 1≤W^2 := by nlinarith only [W1,mul_nonneg (sub_nonneg.mpr W1) wp.le]
  have AW : A^2≤A^2*W^2 := le_mul_of_one_le_right (sq_nonneg _) W2
  have Qb : b^2≤A^2*W^2 := by
    rw [←sq_abs,←mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) bB _
  have Qc : c^2≤A^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) cB _
  have Qd : d^2≤A^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dB _
  have Xb : |b*db|≤A^2*W^2/r := by
    rw [abs_mul]
    exact (mul_le_mul bB jb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have Xc : |c*dc|≤A^2*W/r^2 := by
    rw [abs_mul]
    exact (mul_le_mul cB jc (abs_nonneg _) ap.le).trans_eq (by ring)
  have Xd : |d*dd|≤A^2*W/r^2 := by
    rw [abs_mul]
    exact (mul_le_mul dB jd (abs_nonneg _) ap.le).trans_eq (by ring)
  have lower : A^2*W/r^2≤A^2*W^2/r := by
    have R : 1≤W*r := one_le_mul_of_one_le_of_one_le W1 r1
    have F := mul_le_mul_of_nonneg_left R (show 0≤A^2*W/r^2 by positivity)
    rw [mul_one,show (A^2*W/r^2)*(W*r)=A^2*W^2/r by field_simp [rp.ne']] at F
    exact F
  refine ⟨?_,?_,?_,?_⟩
  · exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (show 0≤b^2+c^2+d^2 by positivity),abs_one]
      linarith only [Qb,Qc,Qd,A2,AW])
  · rw [abs_sub_comm]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (show 0≤(c^2+d^2)/2 by positivity),abs_one]
      linarith only [Qc,Qd,A2])
  · rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have X := (abs_add_le (b*db+c*dc) (d*dd)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add Xb (Xc.trans lower))) (Xd.trans lower))
    exact (mul_le_mul_of_nonneg_left X (by norm_num)).trans_eq (by ring)
  · rw [abs_neg]
    exact ((abs_add_le _ _).trans (add_le_add Xc Xd)).trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_sigma_corrections_read_same_Ernst_jets
#print axioms EMClassification.Tod4.actualOuter_native_sigma_corrections_have_true_log_first_jet_price