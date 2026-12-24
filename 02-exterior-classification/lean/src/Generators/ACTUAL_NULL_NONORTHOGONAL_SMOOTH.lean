import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_NONORTHOGONAL_R2

open Set
open scoped ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual derivatives of the screen disk need not remain
orthonormal. Invert their *same* Gram matrix when constructing the
transverse future-normalized past-null launch vector. -/
theorem horizon_generator_null_nonorthogonal_smooth
    (B : E → ChartBilinear) (k X Y t : E → SpaceTimeModel) {x : E}
    (hB : ContDiffAt ℝ ∞ B x) (hk : ContDiffAt ℝ ∞ k x)
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x)
    (ht : ContDiffAt ℝ ∞ t x) (hkt : B x (k x) (t x) ≠ 0)
    (hd : horizonScreenGramDet (B x) (X x) (Y x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => horizonGeneratorNullNonorthogonal (B y) (k y) (X y) (Y y) (t y)) x := by
  let W := fun y => (B y (k y) (t y))⁻¹ • t y
  have hW : ContDiffAt ℝ ∞ W x := (((hB.clm_apply hk).clm_apply ht).inv hkt).smul ht
  let d := fun y => horizonScreenGramDet (B y) (X y) (Y y)
  have hxx := (hB.clm_apply hX).clm_apply hX
  have hyy := (hB.clm_apply hY).clm_apply hY
  have hxy := (hB.clm_apply hX).clm_apply hY
  have hxw := (hB.clm_apply hX).clm_apply hW
  have hyw := (hB.clm_apply hY).clm_apply hW
  have hD : ContDiffAt ℝ ∞ d x := (hxx.mul hyy).sub (hxy.pow 2)
  let p := fun y => (B y (Y y) (Y y) * B y (X y) (W y) -
    B y (X y) (Y y) * B y (Y y) (W y)) / d y
  let q := fun y => (B y (X y) (X y) * B y (Y y) (W y) -
    B y (X y) (Y y) * B y (X y) (W y)) / d y
  have hP : ContDiffAt ℝ ∞ p x := ((hyy.mul hxw).sub (hxy.mul hyw)).div hD hd
  have hQ : ContDiffAt ℝ ∞ q x := ((hxx.mul hyw).sub (hxy.mul hxw)).div hD hd
  let n := fun y => W y - p y • X y - q y • Y y
  have hn : ContDiffAt ℝ ∞ n x := (hW.sub (hP.smul hX)).sub (hQ.smul hY)
  exact hn.sub ((((hB.clm_apply hn).clm_apply hn).div (contDiffAt_const (c:=(2:ℝ)))
    (by norm_num)).smul hk)

end
end EMClassification
#print axioms EMClassification.horizon_generator_null_nonorthogonal_smooth
