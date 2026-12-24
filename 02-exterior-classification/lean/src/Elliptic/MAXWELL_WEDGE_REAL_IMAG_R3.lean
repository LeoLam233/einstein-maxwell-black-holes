import integration_tod3.StationaryMaxwellExteriorCore
import TOD4_CORRECTED_KILLING_FORMS_R2

/-! Real and imaginary parts of the original Maxwell stress wedge.
The real part already vanishes by opposite-eigenspace orthogonality,
independently of the curvature identity used for its imaginary part. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def complexOriginalTwo (F G : Matrix Ix4 Ix4 ℝ) : Two :=
  fun i j => (F i j : ℂ)+Complex.I*(G i j : ℂ)

def complexOriginalGenerator (T : Ix4 → ℝ) : One := fun i => T i

def complexOriginalWedge (T : Ix4 → ℝ) (F G : Matrix Ix4 Ix4 ℝ) : Three :=
  let P := complexOriginalTwo F G
  wedge12 (iTwo (complexOriginalGenerator T) (fun i j => star (P i j))) P

set_option linter.unusedSimpArgs false in
theorem actualMaxwellWedge_conjugate (T : Ix4 → ℝ) (A : Two) (i j k : Ix4) :
    star (wedge12 (iTwo (complexOriginalGenerator T) (fun a b => star (A a b))) A i j k) =
      wedge12 (iTwo (complexOriginalGenerator T) A) (fun a b => star (A a b)) i j k := by
  simp [wedge12,iTwo,star_sum,star_mul,star_add,star_star,complexOriginalGenerator,
    Complex.star_def,Complex.conj_ofReal,map_add,map_mul,map_sum,mul_comm]

theorem actualMaxwellWedge_re_zero_of_opposite
    (T : Ix4 → ℝ) (A : Two)
    (hSkA : skew A) (hSkB : skew (fun i j => star (A i j)))
    (hOrtho : wedge22 (fun i j => star (A i j)) A = 0)
    (i j k : Ix4) :
    (wedge12 (iTwo (complexOriginalGenerator T) (fun a b => star (A a b))) A i j k).re = 0 := by
  let ZA := wedge12 (iTwo (complexOriginalGenerator T) (fun a b => star (A a b))) A i j k
  let ZB := wedge12 (iTwo (complexOriginalGenerator T) A) (fun a b => star (A a b)) i j k
  have h := interior_of_wedge22 (complexOriginalGenerator T) (fun a b => star (A a b)) A
    hSkB hSkA i j k
  rw [hOrtho] at h
  have h0 : ZA+ZB=0 := by
    simpa only [ZA,ZB,iFour,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using h.symm
  have hConj : star ZA = ZB := actualMaxwellWedge_conjugate T A i j k
  have hRe := congrArg Complex.re h0
  change (ZA+ZB).re = 0 at hRe
  rw [←hConj,Complex.add_re,Complex.star_def,Complex.conj_re] at hRe
  exact (show ZA.re = 0 by linarith only [hRe])

def realPointContraction (T : Ix4 → ℝ) (F : Matrix Ix4 Ix4 ℝ) (i : Ix4) : ℝ :=
  ∑ a : Ix4, T a*F a i

def realPointWedge (A : Ix4 → ℝ) (B : Matrix Ix4 Ix4 ℝ) (i j k : Ix4) : ℝ :=
  A i*B j k+A j*B k i+A k*B i j

theorem actualMaxwellWedge_parts (T : Ix4 → ℝ) (F G : Matrix Ix4 Ix4 ℝ) (i j k : Ix4) :
    (complexOriginalWedge T F G i j k).re =
      realPointWedge (realPointContraction T F) F i j k +
        realPointWedge (realPointContraction T G) G i j k ∧
    (complexOriginalWedge T F G i j k).im =
      realPointWedge (realPointContraction T F) G i j k -
        realPointWedge (realPointContraction T G) F i j k := by
  have hR (a : Ix4) :
      (iTwo (complexOriginalGenerator T) (fun p q => star (complexOriginalTwo F G p q)) a).re =
        realPointContraction T F a := by
    simp only [iTwo,complexOriginalGenerator,complexOriginalTwo,realPointContraction,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.add_re,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,sub_zero,add_zero]
  have hI (a : Ix4) :
      (iTwo (complexOriginalGenerator T) (fun p q => star (complexOriginalTwo F G p q)) a).im =
        -realPointContraction T G a := by
    simp only [iTwo,complexOriginalGenerator,complexOriginalTwo,realPointContraction,
      Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_im,Complex.add_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,add_zero,zero_add,mul_neg,Finset.sum_neg_distrib]
  let P := complexOriginalTwo F G
  let A := iTwo (complexOriginalGenerator T) (fun p q => star (P p q))
  have hAR (a : Ix4) : (A a).re = realPointContraction T F a := hR a
  have hAI (a : Ix4) : (A a).im = -realPointContraction T G a := hI a
  have hP₁ (a b : Ix4) : (P a b).re = F a b := by
    simp [P,complexOriginalTwo,Complex.mul_re]
  have hP₂ (a b : Ix4) : (P a b).im = G a b := by
    simp [P,complexOriginalTwo,Complex.mul_im]
  constructor
  · change (wedge12 A P i j k).re = _
    simp only [wedge12,Complex.add_re,Complex.mul_re,hAR,hAI,hP₁,hP₂,realPointWedge]
    ring
  · change (wedge12 A P i j k).im = _
    simp only [wedge12,Complex.add_im,Complex.mul_im,hAR,hAI,hP₁,hP₂,realPointWedge]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualMaxwellWedge_re_zero_of_opposite
#print axioms EMClassification.Tod4.actualMaxwellWedge_parts