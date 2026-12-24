import integration_tod3.PairedFluxLocalEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! C30R L4797–4803. Pointwise positive geometric control of the
same physical K,E1,B1,c on either weak flux branch. The explicit
multiplier can be bounded on every compact interior chart. -/
namespace EMClassification.Tod3.PairedGeometry

open EMClassification.PairedFlux

noncomputable section

def defectQuadratic (S : ActualPairSlot) : ℝ := S.K₂+sq3 S.E₁+sq3 S.B₁+sq3 S.c

def squareShift (S : ActualPairSlot) (z : ℝ) : ℝ :=
  S.r*Az S.σ z/(1+S.r^2)-S.r*S.δ

def defectWeight (S : ActualPairSlot) (z : ℝ) : ℝ :=
  3+2/(1+S.r^2)+(2*(squareShift S z)^2+4*S.δ^2)*(1+S.r^2)/Dz S.r S.δ S.σ z

theorem exact_H_defect_coercivity (S : ActualPairSlot) {z : ℝ} (ht : S.t≤z) (hz : z≤1) :
    0<defectWeight S z ∧ defectQuadratic S ≤ defectWeight S z*S.H z := by
  let J : ℝ := 1+S.r^2
  let D : ℝ := Dz S.r S.δ S.σ z
  let L : ℝ := S.r*Az S.σ z/J
  let Q' : V3 := S.Q₀-L • S.C
  let shift : ℝ := squareShift S z
  have jp : 0<J := by dsimp [J]; positivity
  have dp : 0<D := S.same_fields_last_square_positive ht hz
  have row : S.H z = S.K₂/2+sq3 S.P+J*sq3 Q'+(D/J)*sq3 S.C :=
    S.same_fields_diagonal z
  have H : 0≤S.H z := original_H_nonneg S ht hz
  have CC := norm_sq3_nonneg S.C
  have QQ := norm_sq3_nonneg Q'
  have PP := norm_sq3_nonneg S.P
  have KK := S.K_nonneg
  have qh : 0≤(D/J)*sq3 S.C := mul_nonneg (div_nonneg dp.le jp.le) CC
  have jh : 0≤J*sq3 Q' := mul_nonneg jp.le QQ
  have K : S.K₂≤2*S.H z := by linarith only [row,PP,qh,jh]
  have P : sq3 S.P≤S.H z := by linarith only [row,KK,qh,jh]
  have Q : sq3 Q'≤S.H z/J := by
    apply (le_div_iff₀ jp).2
    linarith only [row,PP,qh,KK]
  have C : sq3 S.C≤(J/D)*S.H z := by
    have m : (D/J)*sq3 S.C≤S.H z := by linarith only [row,PP,jh,KK]
    have h := mul_le_mul_of_nonneg_left m (div_nonneg jp.le dp.le)
    have c : (J/D)*(D/J)=1 := by field_simp [jp.ne',dp.ne']
    rwa [←mul_assoc,c,one_mul] at h
  have hrot : (rotate S.a S.j S.E₁ S.B₁).2=Q'+shift • S.C := by
    unfold Q' shift L squareShift ActualPairSlot.Q₀
    rw [sub_smul]
    abel
  have qrot : sq3 ((rotate S.a S.j S.E₁ S.B₁).2)≤2*sq3 Q'+2*shift^2*sq3 S.C := by
    rw [hrot]
    have q := sq3_sub_le_two Q' (-(shift • S.C))
    have sqn : sq3 (-(shift • S.C))=shift^2*sq3 S.C := by
      rw [←neg_smul,sq3_smul,neg_sq]
    rw [sub_neg_eq_add,sqn] at q
    nlinarith only [q]
  have prs : sq3 S.E₁+sq3 S.B₁ ≤ sq3 S.P+2*sq3 Q'+2*shift^2*sq3 S.C := by
    have q := (source_rotation S.a S.j S.E₁ S.B₁).1
    change sq3 S.P+sq3 ((rotate S.a S.j S.E₁ S.B₁).2)=sq3 S.E₁+sq3 S.B₁ at q
    linarith only [q,qrot]
  have c_eq : sq3 S.c=4*S.δ^2*sq3 S.C := by
    rw [(physical_slot_scaled_fields S).1,sq3_smul]
    ring
  have hnn : 0≤2*shift^2+4*S.δ^2 :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
  refine ⟨?_,?_⟩
  · change 0<3+2/J+(2*shift^2+4*S.δ^2)*J/D
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (by norm_num) jp.le))
      (div_nonneg (mul_nonneg hnn jp.le) dp.le)
  · change defectQuadratic S ≤ (3+2/J+(2*shift^2+4*S.δ^2)*J/D)*S.H z
    unfold defectQuadratic
    rw [c_eq]
    have w := mul_le_mul_of_nonneg_left C hnn
    calc
      _ ≤ S.K₂+sq3 S.P+2*sq3 Q'+(2*shift^2+4*S.δ^2)*sq3 S.C := by nlinarith only [prs]
      _ ≤ 2*S.H z+S.H z+2*(S.H z/J)+(2*shift^2+4*S.δ^2)*(J/D*S.H z) := by
        have q₂ := mul_le_mul_of_nonneg_left Q (show (0:ℝ)≤2 by norm_num)
        linarith only [K,P,q₂,w]
      _ = _ := by ring

theorem H_affine_interval (S : ActualPairSlot) {z₁ z₂ w : ℝ} :
    S.H (w*z₁+(1-w)*z₂)=w*S.H z₁+(1-w)*S.H z₂ := by
  unfold ActualPairSlot.H physicalH dot3
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

def commonDefectWeight (S : ActualPairSlot) : ℝ := defectWeight S S.t+defectWeight S 1

theorem actual_interval_coercive (S : ActualPairSlot) (t1 : S.t<1) {z : ℝ}
    (ht : S.t≤z) (hz : z≤1) : defectQuadratic S≤commonDefectWeight S*S.H z := by
  obtain ⟨a,ha⟩ := exact_H_defect_coercivity S le_rfl t1.le
  obtain ⟨b,hb⟩ := exact_H_defect_coercivity S t1.le le_rfl
  have sT := original_H_nonneg S le_rfl t1.le
  have s1 := original_H_nonneg S t1.le le_rfl
  have cT : defectQuadratic S≤commonDefectWeight S*S.H S.t :=
    ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b.le) sT)
  have c1 : defectQuadratic S≤commonDefectWeight S*S.H 1 :=
    hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left a.le) s1)
  let w := (1-z)/(1-S.t)
  have p : 0<1-S.t := sub_pos.mpr t1
  have w0 : 0≤w := div_nonneg (sub_nonneg.mpr hz) p.le
  have w1 : w≤1 := (div_le_iff₀ p).2 (by linarith only [ht])
  have ew : w*S.t+(1-w)*1=z := by dsimp [w]; field_simp [p.ne']; ring
  have R := H_affine_interval (z₁:=S.t) (z₂:=1) (w:=w) S
  rw [ew] at R
  have h1 := mul_le_mul_of_nonneg_left cT w0
  have h2 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr w1)
  rw [R]
  nlinarith only [h1,h2]

#print axioms exact_H_defect_coercivity
#print axioms H_affine_interval
#print axioms actual_interval_coercive

end
end EMClassification.Tod3.PairedGeometry
