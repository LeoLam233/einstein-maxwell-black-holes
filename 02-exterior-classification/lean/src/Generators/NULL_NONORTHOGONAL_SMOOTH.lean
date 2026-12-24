import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_NONORTHOGONAL_R2

open scoped ContDiff
namespace EMClassification
noncomputable section

theorem horizon_generator_null_nonorthogonal_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → ChartBilinear) (k X Y t : E → SpaceTimeModel) {x : E} {n : WithTop ENat}
    (hB : ContDiffAt ℝ n B x) (hk : ContDiffAt ℝ n k x)
    (hX : ContDiffAt ℝ n X x) (hY : ContDiffAt ℝ n Y x) (ht : ContDiffAt ℝ n t x)
    (hD : B x (k x) (t x) ≠ 0)
    (hGram : horizonScreenGramDet (B x) (X x) (Y x) ≠ 0) :
    ContDiffAt ℝ n (fun y => horizonGeneratorNullNonorthogonal (B y) (k y) (X y) (Y y) (t y)) x := by
  let W := fun y => (B y (k y) (t y))⁻¹ • t y
  let d := fun y => horizonScreenGramDet (B y) (X y) (Y y)
  let p := fun y => (B y (Y y) (Y y) * B y (X y) (W y) -
    B y (X y) (Y y) * B y (Y y) (W y))/d y
  let q := fun y => (B y (X y) (X y) * B y (Y y) (W y) -
    B y (X y) (Y y) * B y (X y) (W y))/d y
  let v := fun y => W y-p y • X y-q y • Y y
  have hW : ContDiffAt ℝ n W x := (((hB.clm_apply hk).clm_apply ht).inv hD).smul ht
  have hXX := (hB.clm_apply hX).clm_apply hX
  have hYY := (hB.clm_apply hY).clm_apply hY
  have hXY := (hB.clm_apply hX).clm_apply hY
  have hXW := (hB.clm_apply hX).clm_apply hW
  have hYW := (hB.clm_apply hY).clm_apply hW
  have hd : ContDiffAt ℝ n d x := (hXX.mul hYY).sub (hXY.pow 2)
  have hp : ContDiffAt ℝ n p x := ((hYY.mul hXW).sub (hXY.mul hYW)).div hd hGram
  have hq : ContDiffAt ℝ n q x := ((hXX.mul hYW).sub (hXY.mul hXW)).div hd hGram
  have hv : ContDiffAt ℝ n v x := (hW.sub (hp.smul hX)).sub (hq.smul hY)
  exact hv.sub ((((hB.clm_apply hv).clm_apply hv).div (contDiffAt_const (c:=(2:ℝ)))
    (by norm_num)).smul hk)

end
end EMClassification
#print axioms EMClassification.horizon_generator_null_nonorthogonal_contDiffAt