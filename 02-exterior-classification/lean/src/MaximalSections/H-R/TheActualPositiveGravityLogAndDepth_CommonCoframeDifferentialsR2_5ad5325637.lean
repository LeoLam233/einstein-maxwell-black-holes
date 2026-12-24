import C30RTod5TheSameDegeneratePowerClockColumnsAreOneTrueInvertibleNativePhysicalCoframeR3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

local notation "N" => C30RTod5GaussianChartModel
private def c30rTod5PositiveTimeScale (κ:ℝ) : N→L[ℝ]N :=
  (κ • ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ×ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ))

def c30rTod5PositiveGaussianRelativeFrame (κ σ ρ:ℝ) : N→L[ℝ]SpaceTimeModel :=
  (c30rTod5GaussianNativeClockFrame 1 σ (κ*ρ)).comp (c30rTod5PositiveTimeScale κ)

def c30rTod5GaussianPositiveRawLogClock (κ σ:ℝ) (z:SpaceTimeModel) : ℝ :=
  σ*(axisRead 0 z-(2*κ)⁻¹*Real.log (axisRead 1 z))

/-- In the original four Gaussian columns, the stationary logarithmic
clock is read by the signed, rescaled time leg and kills all three
literal spatial legs. The logarithm of the original positive
Gaussian radius is not replaced by the square-root radius. -/
theorem c30rTod5_the_actual_positive_gravity_log_clock_and_original_log_depth_read_one_invertible_physical_frame
    (κ σ ρ:ℝ) (kp:0<κ) (rp:0<ρ) (σ₂:σ^2=1) (z:SpaceTimeModel)
    (rad:axisRead 1 z=κ*ρ^2/2) :
    let L:=c30rTod5PositiveGaussianRelativeFrame κ σ ρ
    let t:=c30rTod5GaussianPositiveRawLogClock κ σ
    let ℓ:=c30rTod5GaussianRawLogDepth
    Function.Bijective L ∧ ContDiffAt ℝ ∞ t z ∧ ContDiffAt ℝ ∞ ℓ z ∧
      (∀ w:N,fderiv ℝ t z (L w)=ρ⁻¹*w.1) ∧
      (∀ w:N,fderiv ℝ ℓ z (L w)=(-2*ρ⁻¹)*w.2.1) ∧
      0<fderiv ℝ t z (-σ • eAxis 1) ∧
      ∀ w:N,(L w).ofLp=![σ*ρ⁻¹*w.1+(κ*ρ)⁻¹*w.2.1,(κ*ρ)*w.2.1,w.2.2.1,w.2.2.2] := by
  intro L t ℓ
  let r:=axisRead 1 z
  have R : 0<r:=by
    change 0<axisRead 1 z
    rw [rad]
    positivity
  have scale : ∀ w:N,c30rTod5PositiveTimeScale κ w=(κ*w.1,w.2) := fun _=>rfl
  have scaleBij : Bijective (c30rTod5PositiveTimeScale κ) := by
    let W : N→N := fun w=>(κ⁻¹*w.1,w.2)
    have a : LeftInverse W (c30rTod5PositiveTimeScale κ) := by
      intro w
      rw [scale]
      exact Prod.ext (by dsimp [W];rw [←mul_assoc,inv_mul_cancel₀ kp.ne',one_mul]) rfl
    have b : RightInverse W (c30rTod5PositiveTimeScale κ) := by
      intro w
      rw [scale]
      exact Prod.ext (by dsimp [W];rw [←mul_assoc,mul_inv_cancel₀ kp.ne',one_mul]) rfl
    exact ⟨a.injective,b.surjective⟩
  have bij : Bijective L :=
    (c30rTod5_the_actual_gaussian_power_clock_shear_has_an_exact_full_native_inverse
      1 σ (κ*ρ) σ₂ (mul_pos kp rp)).comp scaleBij
  have col (w:N) : L w =
      (σ*ρ⁻¹*w.1+(κ*ρ)⁻¹*w.2.1) • eAxis 0+((κ*ρ)*w.2.1) • eAxis 1+
        w.2.2.1 • eAxis 2+w.2.2.2 • eAxis 3 := by
    change c30rTod5GaussianNativeClockFrame 1 σ (κ*ρ) (c30rTod5PositiveTimeScale κ w)=_
    rw [scale,c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    unfold c30rTod5GaussianSpatialTemporalColumns
    dsimp only [Prod.fst,Prod.snd]
    rw [show σ*(κ*ρ)⁻¹*(κ*w.1)+(1/(κ*ρ))*w.2.1=
      σ*ρ⁻¹*w.1+(κ*ρ)⁻¹*w.2.1 by field_simp [kp.ne',rp.ne']]
  have ev (i j:Ix4) : axisRead i (eAxis j)=if i=j then 1 else 0 := by simp [axisRead,eAxis,eq_comm]
  have v₀(w:N) : axisRead 0 (L w)=σ*ρ⁻¹*w.1+(κ*ρ)⁻¹*w.2.1 := by
    rw [col];norm_num [ev,map_add,map_smul,smul_eq_mul]
  have v₁(w:N) : axisRead 1 (L w)=(κ*ρ)*w.2.1 := by
    rw [col];norm_num [ev,map_add,map_smul,smul_eq_mul]
  have logSmooth : ContDiffAt ℝ ∞ (fun z:SpaceTimeModel=>Real.log (axisRead 1 z)) z :=
    (Real.contDiffAt_log.mpr R.ne').comp z (axisRead 1).contDiff.contDiffAt
  have logDiff : HasFDerivAt (fun z:SpaceTimeModel=>Real.log (axisRead 1 z))
      (r⁻¹ • axisRead 1) z := by
    have hl : HasDerivAt Real.log r⁻¹ (axisRead 1 z) := Real.hasDerivAt_log R.ne'
    exact hl.comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have tDiff : HasFDerivAt t (σ • (axisRead 0-(2*κ)⁻¹ • (r⁻¹ • axisRead 1))) z :=
    ((axisRead 0).hasFDerivAt.sub (logDiff.const_smul (2*κ)⁻¹)).const_smul σ
  have ℓDiff : HasFDerivAt ℓ (-(r⁻¹ • axisRead 1)) z := logDiff.neg
  have tS : ContDiffAt ℝ ∞ t z :=
    contDiffAt_const.mul ((axisRead 0).contDiff.contDiffAt.sub (contDiffAt_const.mul logSmooth))
  have ℓS : ContDiffAt ℝ ∞ ℓ z := logSmooth.neg
  have rr : r=κ*ρ^2/2 := rad
  refine ⟨bij,tS,ℓS,fun w=>?_,fun w=>?_,?_,fun w=>?_⟩
  · rw [tDiff.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,v₀,v₁,rr]
    field_simp [kp.ne',rp.ne'] <;> ring_nf <;> simp [σ₂]
  · rw [ℓDiff.fderiv]
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,v₁,rr]
    field_simp [kp.ne',rp.ne']
  · rw [tDiff.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,map_smul,ev,
      if_pos,show ¬ ((0:Ix4)=1) by decide,if_false,mul_zero,sub_zero]
    have pos : 0<(2*κ)⁻¹*r⁻¹ := mul_pos (inv_pos.mpr (mul_pos zero_lt_two kp)) (inv_pos.mpr R)
    change 0 < -σ*(σ*(0-(2*κ)⁻¹*(r⁻¹*1)))
    rw [show -σ*(σ*(0-(2*κ)⁻¹*(r⁻¹*1)))=σ^2*((2*κ)⁻¹*r⁻¹) by ring,σ₂,one_mul]
    exact pos
  · rw [col]
    funext i
    fin_cases i <;> simp [eAxis]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_gravity_log_clock_and_original_log_depth_read_one_invertible_physical_frame
