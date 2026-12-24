import TOD4_HORIZONTAL_CONTACT_DIVERGENCE_R3

/-! C30R (contactquad). It is obtained in the original four-field
horizontal frame at a true zero of q and dq, using precisely the
rotation that is the identity at p=j=0. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
noncomputable section

theorem horizontalContact_zero_read_X
    (m A u r b : ℝ) (X : V3) (hR : r=1-u/2) (hMA : m=r-A)
    (hNorm : m^2-sq3 X=A^2+b^2+u-1) :
    sq3 X=2*m*r-u^2/4-b^2 := by
  have hm : A=r-m := by linarith only [hMA]
  rw [hm,hR] at hNorm
  rw [hR]
  nlinarith only [hNorm]

theorem horizontalContact_dot_smul_right (a : ℝ) (U V : V3) :
    dot3 U (a • V) = a*dot3 U V := by
  simp [dot3,smul_eq_mul]
  ring

theorem horizontalContact_rotate_cross (p j : ℝ) (E B : V3) :
    cross3 (rotate p j E B).1 (rotate p j E B).2 = cross3 E B := by
  let u := p^2+j^2
  by_cases hu : u=0
  · simp only [rotate,show p^2+j^2=0 from hu,ite_true]
  · have hu1 : 0 < u := lt_of_le_of_ne (by dsimp [u]; positivity) (Ne.symm hu)
    let a := Real.sqrt u
    let U := (rotate p j E B).1
    let V := (rotate p j E B).2
    have ha : a ≠ 0 := (Real.sqrt_pos.2 hu1).ne'
    have h₂ : a^2 = p^2+j^2 := Real.sq_sqrt hu1.le
    have hR := source_rotation p j E B
    have hScaled : cross3 (a • U) (a • V) = a^2 • cross3 U V := by
      rw [horizontalCross3_smul]
      funext i
      fin_cases i <;> simp [cross3,smul_eq_mul] <;> ring
    have hRaw : cross3 (pRaw p j E B) (qRaw p j E B) = (p^2+j^2) • cross3 E B := by
      funext i
      fin_cases i <;> simp [cross3,pRaw,qRaw,smul_eq_mul] <;> ring
    have hEq : a^2 • cross3 U V = a^2 • cross3 E B :=
      hScaled.symm.trans ((congrArg₂ cross3 hR.2.1 hR.2.2).trans (hRaw.trans (by rw [h₂])))
    funext i
    have hi := congrFun hEq i
    change a^2*(cross3 U V i)=a^2*(cross3 E B i) at hi
    exact mul_left_cancel₀ (pow_ne_zero 2 ha) hi

def contactQuadraticActual (K₂ m r a b : ℝ) (X B KX U V : V3) : ℝ :=
  let W := cross3 X U
  (1/2)*sq3 (B+a • V)+K₂+(2*a/r)*dot3 KX U+
    sq3 B+(a/r)*dot3 B ((2*b) • U+W)+(1+m)*sq3 V+(2/r)*dot3 V W+
    (1+m-a^2+(2*(1+m)*a^2/r))*sq3 U

theorem horizontalContact_quadratic_at_zero
    (K₂ m r a b : ℝ) (X E B c KX U V : V3) (hm : m ≠ 0) (hr : r ≠ 0)
    (hWeight : 2*r+a^2=2) (hMC : m • c=B+a • V)
    (hE : r • E = (-((1+m)*a)) • U-KX-b • B+(m/2) • cross3 X c) :
    contactJActual m m (sq3 U+sq3 V) K₂ (dot3 X (cross3 U V)) c E B (a • U) =
      contactQuadraticActual K₂ m r a b X B KX U V := by
  let Z := cross3 X c
  let W := cross3 X U
  let eu := dot3 E U
  let ku := dot3 KX U
  let bu := dot3 B U
  let bw := dot3 B W
  let vw := dot3 V W
  let s := sq3 U
  have hZ : -m*dot3 Z U = bw+a*vw := by
    have hCross := congrArg (cross3 X) hMC
    rw [horizontalCross3_smul,horizontalCross3_add,horizontalCross3_smul] at hCross
    have hT := congrArg (dot3 U) hCross
    change dot3 U (m • Z) = dot3 U (cross3 X B+a • cross3 X V) at hT
    dsimp only [Z,W,bw,vw] at hT ⊢
    simp [dot3,cross3,smul_eq_mul] at hT ⊢
    linear_combination -hT
  have hS : m^2*sq3 c = sq3 (B+a • V) := by
    rw [←sq3_smul, hMC]
  have hEU : r*eu = -(1+m)*a*s-ku-b*bu-(bw+a*vw)/2 := by
    have hEd := congrArg (dot3 U) hE
    change dot3 U (r • E) = _ at hEd
    have hZ' : m*dot3 Z U = -(bw+a*vw) := by linarith only [hZ]
    unfold eu ku bu s Z at *
    simp [dot3,sq3,smul_eq_mul] at hEd hZ' ⊢
    linear_combination hEd+hZ'/2
  have hTw : dot3 X (cross3 U V) = vw := by
    unfold vw W
    simp [dot3,cross3]
    ring
  have hQ : dot3 B ((2*b) • U+W) = 2*b*bu+bw := by
    unfold bu bw
    simp [dot3,smul_eq_mul]
    ring
  have hRes : a^2/r+2=2/r := by field_simp; linarith only [hWeight]
  unfold contactJActual contactQuadraticActual
  change K₂+(m^2-m^2/2)*sq3 c+sq3 B+(1+m)*(s+sq3 V)-sq3 (a • U)-
      2*dot3 E (a • U)+(2*m/m)*dot3 X (cross3 U V) =
    (1/2)*sq3 (B+a • V)+K₂+(2*a/r)*ku+
      sq3 B+(a/r)*dot3 B ((2*b) • U+W)+(1+m)*sq3 V+(2/r)*vw+
      (1+m-a^2+2*(1+m)*a^2/r)*s
  have hM2 : (m^2-m^2/2)*sq3 c=(1/2)*sq3 (B+a • V) := by
    linear_combination hS/2
  have hTwo : 2*m/m=2 := by field_simp
  rw [hM2,hTwo,sq3_smul,horizontalContact_dot_smul_right,hTw,hQ]
  change _ - 2*(a*eu)+2*vw = _
  rw [show eu=(-(1+m)*a*s-ku-b*bu-(bw+a*vw)/2)/r from (eq_div_iff hr).2 (by simpa only [mul_comm r eu] using hEU)]
  have hLeft : a^2*vw/r+2*vw=2/r*vw := by
    linear_combination hRes*vw
  linear_combination hLeft

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalContact_zero_read_X
#print axioms EMClassification.Tod4.horizontalContact_rotate_cross
#print axioms EMClassification.Tod4.horizontalContact_quadratic_at_zero