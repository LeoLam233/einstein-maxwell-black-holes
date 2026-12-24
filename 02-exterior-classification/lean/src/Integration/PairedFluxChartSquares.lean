import integration_tod3.PairedFluxCoercivity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L4593–4659: the charged off-diagonal variables completed into
the actual four squares, in any fixed spatial orthonormal frame.
The rotation at zero first-potential is the identity, as in the paper. -/
namespace EMClassification.Tod3.PairedGeometry

open EMClassification.PairedFlux
noncomputable section

abbrev V3 := Fin 3→ℝ

def dot3 (a b : V3) : ℝ := a 0*b 0+a 1*b 1+a 2*b 2
def sq3 (a : V3) : ℝ := dot3 a a
def cross3 (a b : V3) : V3 :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

theorem norm_sq3_nonneg (v : V3) : 0 ≤ sq3 v := by
  unfold sq3 dot3
  nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem norm_sq3_zero (v : V3) : sq3 v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    unfold sq3 dot3 at hv
    funext i
    fin_cases i
    · change v 0 = 0
      nlinarith only [hv,sq_nonneg (v 1),sq_nonneg (v 2)]
    · change v 1 = 0
      nlinarith only [hv,sq_nonneg (v 0),sq_nonneg (v 2)]
    · change v 2 = 0
      nlinarith only [hv,sq_nonneg (v 0),sq_nonneg (v 1)]
  · rintro rfl
    simp [sq3,dot3]

theorem sq3_smul (r : ℝ) (v : V3) : sq3 (r • v) = r^2*sq3 v := by
  simp [sq3,dot3,Pi.smul_apply,smul_eq_mul]; ring

theorem dot3_self_cross (x v : V3) : dot3 v (cross3 x v) = 0 := by
  simp [dot3,cross3]; ring

theorem cross3_Lagrange (x v : V3) : sq3 (cross3 x v) = sq3 x * sq3 v - (dot3 x v)^2 := by
  simp [sq3,dot3,cross3]; ring

theorem sq3_structured_map (d e : ℝ) (x v : V3) :
    sq3 (d • v+e • cross3 x v) ≤ (d^2+e^2*sq3 x)*sq3 v := by
  have ex : sq3 (d • v+e • cross3 x v) =
      d^2*sq3 v+e^2*sq3 (cross3 x v)+2*d*e*dot3 v (cross3 x v) := by
    simp [sq3,dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [ex,dot3_self_cross,cross3_Lagrange]
  nlinarith only [mul_nonneg (sq_nonneg e) (sq_nonneg (dot3 x v))]

def pRaw (a j : ℝ) (E B : V3) : V3 := a • E + j • B
def qRaw (a j : ℝ) (E B : V3) : V3 := a • B - j • E

def rotate (a j : ℝ) (E B : V3) : V3×V3 :=
  let u := a^2+j^2
  if u=0 then (E,B)
  else ((Real.sqrt u)⁻¹ • pRaw a j E B,(Real.sqrt u)⁻¹ • qRaw a j E B)

theorem source_rotation (a j : ℝ) (E B : V3) :
    let u := a^2 + j^2
    let p := (rotate a j E B).1
    let q := (rotate a j E B).2
    sq3 p+sq3 q = sq3 E+sq3 B ∧ Real.sqrt u • p=pRaw a j E B ∧
      Real.sqrt u • q=qRaw a j E B := by
  dsimp only
  unfold rotate
  dsimp only
  split
  · next h =>
    have ha : a=0 := by nlinarith only [h,sq_nonneg j]
    have hj : j=0 := by nlinarith only [h,sq_nonneg a]
    simp [pRaw,qRaw,ha,hj]
  · next h =>
    let u := a^2+j^2
    let r := Real.sqrt u
    have rq : r^2=u := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg j))
    have rn : r≠0 := (Real.sqrt_pos.2 (lt_of_le_of_ne
      (add_nonneg (sq_nonneg a) (sq_nonneg j)) (Ne.symm h))).ne'
    change sq3 (r⁻¹ • pRaw a j E B)+sq3 (r⁻¹ • qRaw a j E B)=sq3 E+sq3 B ∧
      r • (r⁻¹ • pRaw a j E B)=pRaw a j E B ∧
      r • (r⁻¹ • qRaw a j E B)=qRaw a j E B
    refine ⟨?_,by simp [smul_smul,rn],by simp [smul_smul,rn]⟩
    rw [sq3_smul,sq3_smul,← mul_add]
    have R : sq3 (pRaw a j E B)+sq3 (qRaw a j E B)=u*(sq3 E+sq3 B) := by
      simp [pRaw,qRaw,u,sq3,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [R,←rq,←mul_assoc,←mul_pow,inv_mul_cancel₀ rn,one_pow,one_mul]

def physicalH (K₂ p n W₀ z : ℝ) (E₁ B₁ B Q c : V3) : ℝ :=
  K₂/2 + sq3 E₁+sq3 B₁+sq3 B+dot3 ((-p+n*z) • B+Q) c- (n^2+W₀)/4*sq3 c

def scaleH (K₂ r δ σ z : ℝ) (P Q₀ C : V3) : ℝ :=
  let ρ := 1-δ
  let B := (2*ρ) • C-r • Q₀
  let Q := r • Q₀-(r^2*δ) • C
  K₂/2+sq3 P+sq3 (Q₀-(r*δ) • C)+sq3 B+
    2*dot3 ((1-2*ρ+σ*z) • B+δ • Q) C-
      (σ^2+W1 δ (σ^2)-r^2*δ^2)*sq3 C

def Az (σ z : ℝ) : ℝ := 1+σ*z
def Dz (r δ σ z : ℝ) : ℝ :=
  let ρ := 1-δ
  (1+r^2)*(2*ρ-ρ^2-2*σ^2+4*ρ*σ*z)-r^2*(Az σ z)^2

theorem source_diagonal_identity (K₂ r δ σ z : ℝ) (P Q₀ C : V3) :
    scaleH K₂ r δ σ z P Q₀ C =
    K₂/2+sq3 P+(1+r^2)*sq3 (Q₀-(r*Az σ z/(1+r^2)) • C)+
      (Dz r δ σ z/(1+r^2))*sq3 C := by
  have J : 0 < 1+r^2 := by positivity
  simp only [scaleH,Dz,Az,W1,dot3,sq3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [J.ne']; ring

theorem normalized_is_original {K₂ r δ σ z p n W₀ : ℝ} {P Q₀ C E₁ B₁ B Q c : V3}
    (δp : p*δ = 1-2*δ) (δn : n*δ=σ) (δW : W₀*δ^2=W1 δ (σ^2)-r^2*δ^2)
    (hS : sq3 E₁+sq3 B₁=sq3 P+sq3 (Q₀-(r*δ) • C))
    (hB : B=(2*(1-δ)) • C-r • Q₀) (hQ : Q=r • Q₀-(r^2*δ) • C)
    (hc : c=(2*δ) • C) :
    physicalH K₂ p n W₀ z E₁ B₁ B Q c = scaleH K₂ r δ σ z P Q₀ C := by
  have hdot :
      dot3 ((-p+n*z) • B+Q) ((2*δ) • C) =
        2*dot3 ((1-2*(1-δ)+σ*z) • B+δ • Q) C := by
    have E : (-p+n*z)*δ = 1-2*(1-δ)+σ*z := by
      rw [add_mul,neg_mul,mul_right_comm n z δ,δp,δn]
      ring
    simp only [dot3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (2*(B 0*C 0+B 1*C 1+B 2*C 2))*E
  have hn : n^2*δ^2=σ^2 := by rw [←mul_pow,δn]
  have hsub : (n^2+W₀)/4*sq3 ((2*δ) • C) =
      (σ^2+W1 δ (σ^2)-r^2*δ^2)*sq3 C := by
    rw [sq3_smul]
    calc
      _ = (n^2*δ^2+W₀*δ^2)*sq3 C := by ring
      _ = _ := by rw [hn,δW]; ring
  unfold physicalH scaleH
  dsimp only
  rw [hc,hdot,hsub,hB,hQ]
  linarith only [hS]

#print axioms norm_sq3_zero
#print axioms cross3_Lagrange
#print axioms sq3_structured_map
#print axioms source_rotation
#print axioms source_diagonal_identity
#print axioms normalized_is_original

end
end EMClassification.Tod3.PairedGeometry
