import integration_tod3.StationaryPhysicalMaxwell
import integration_tod3.StationaryHodgeConformal
import integration_tod3.StationaryRankPullback
import integration_tod3.StationaryStressVariation

/-! At a physical chart point the complex unit operation acts on the
two actual real Maxwell forms. Hodge linearity is proved on the
production hodgeTwo, not assumed for a proxy stress. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

theorem actual_raiseTwo_point_linearity (g F W : Cov2) (x : SpaceTimeModel)
    (P : Cov2) (a b : ℝ) (h : ∀ i j,P x i j=a*F x i j+b*W x i j) (i j : Ix4) :
    raiseTwo g P x i j=a*raiseTwo g F x i j+b*raiseTwo g W x i j := by
  unfold raiseTwo
  simp only [h,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  ring

theorem actual_Hodge_point_linearity (g F W : Cov2) (x : SpaceTimeModel)
    (P : Cov2) (a b : ℝ) (h : ∀ i j,P x i j=a*F x i j+b*W x i j) (i j : Ix4) :
    hodgeTwo g P x i j=a*hodgeTwo g F x i j+b*hodgeTwo g W x i j := by
  unfold hodgeTwo
  simp only [actual_raiseTwo_point_linearity g F W x P a b h,mul_add,Finset.sum_add_distrib]
  have hK (c : ℝ) (T : Ix4→Ix4→ℝ) :
      (∑ u,∑ v,leviCivita i j u v*(c*T u v))=c*∑ u,∑ v,leviCivita i j u v*T u v := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    ring
  rw [hK a (fun u v=>raiseTwo g F x u v),hK b (fun u v=>raiseTwo g W x u v)]
  ring

theorem actual_rank_complex_as_real_Pull (A : R4) (Z : Two) (i j : Ix4) :
    (pullActualTwo (fun a i=>(A a i:ℂ)) Z i j).re =
      (A.transpose*Matrix.of (fun a b=> (Z a b).re)*A) i j := by
  unfold pullActualTwo
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,Complex.mul_im,add_zero,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

theorem actual_rank_complex_as_imag_Pull (A : R4) (Z : Two) (i j : Ix4) :
    (pullActualTwo (fun a i=>(A a i:ℂ)) Z i j).im =
      (A.transpose*Matrix.of (fun a b=> (Z a b).im)*A) i j := by
  unfold pullActualTwo
  simp only [Complex.im_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,Complex.mul_im,add_zero,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

theorem actual_point_Hodge_after_complex_scaling (g : Cov2) (Z : SpaceTimeModel→Two)
    (q : SpaceTimeModel→ℂ) (x : SpaceTimeModel)
    (hRe : hodgeTwo g (readRealTwo Z) x=readImagTwo Z x)
    (hIm : hodgeTwo g (readImagTwo Z) x= -(readRealTwo Z x)) :
    hodgeTwo g (readRealTwo (fun y=>scaleForm (q y) (Z y))) x =
      readImagTwo (fun y=>scaleForm (q y) (Z y)) x := by
  ext i j
  have h (a b : Ix4) :
      readRealTwo (fun y=>scaleForm (q y) (Z y)) x a b =
        (q x).re*readRealTwo Z x a b+(-(q x).im)*readImagTwo Z x a b := by
    unfold readRealTwo readImagTwo scaleForm
    simp only [Complex.mul_re,neg_mul]
    ring
  rw [actual_Hodge_point_linearity g (readRealTwo Z) (readImagTwo Z) x _ _ _ h,hRe,hIm]
  unfold readRealTwo readImagTwo scaleForm
  change (q x).re*(Z x i j).im+(-(q x).im)* (-(Z x i j).re) = (q x*Z x i j).im
  rw [Complex.mul_im]
  ring

#print axioms actual_Hodge_point_linearity
#print axioms actual_rank_complex_as_real_Pull
#print axioms actual_rank_complex_as_imag_Pull
#print axioms actual_point_Hodge_after_complex_scaling
end
end EMClassification.Tod3.StationaryTransform

