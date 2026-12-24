import C30RTod5OneOriginalPhysicalZoomReadsAllActualLateExtremeRoofsOnTheirBufferedUncutDepthWindowsAndTheirSameGaussianEvents

namespace EMClassification.Tod4
open Set Filter Real
open scoped Topology
noncomputable section
set_option autoImplicit false

def c30rTod5OriginalExtremeScaleHeightModulus (B ε:ℝ):ℝ:=B*ε+34*Real.sqrt ε

theorem c30rTod5_the_actual_extreme_scale_height_modulus_vanishes_at_the_original_zero_scale (B:ℝ):
    Tendsto (c30rTod5OriginalExtremeScaleHeightModulus B) (𝓝 0) (𝓝 0):=by
  have h:Continuous (c30rTod5OriginalExtremeScaleHeightModulus B):=by
    unfold c30rTod5OriginalExtremeScaleHeightModulus
    exact (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt)
  have h₀:ContinuousAt (c30rTod5OriginalExtremeScaleHeightModulus B) (0:ℝ):=h.continuousAt
  simpa only [c30rTod5OriginalExtremeScaleHeightModulus,mul_zero,Real.sqrt_zero,add_zero] using h₀.tendsto

/-- Read the same power height after its actual small fixed-alpha time
scale. There is one explicit continuous modulus on the entire ratio
window, independent of the particular late height or deformation
parameter. -/
theorem c30rTod5_the_same_extreme_power_height_gives_one_vanishing_scaled_modulus_on_every_actual_buffered_ratio
    (B ε x w:ℝ)(ep:0<ε)(xp:(1/4:ℝ)≤x)
    (height:|w|≤B+17*(Real.exp (-(-Real.log (ε*x))))^(-(1/2:ℝ))):
    |ε*w|≤c30rTod5OriginalExtremeScaleHeightModulus B ε:=by
  have x0:0<x:=(by norm_num : (0:ℝ)<1/4).trans_le xp
  have r0:0<ε*x:=mul_pos ep x0
  have root:0<Real.sqrt ε:=Real.sqrt_pos.mpr ep
  have sq:1/2≤Real.sqrt x:=by
    rw [show (1/2:ℝ)=Real.sqrt (1/4:ℝ) by
      rw [show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt xp
  have term:ε*(ε*x)^(-(1/2:ℝ))≤2*Real.sqrt ε:=by
    rw [Real.rpow_neg r0.le,←Real.sqrt_eq_rpow,Real.sqrt_mul ep.le,←div_eq_mul_inv]
    apply (div_le_iff₀ (mul_pos root (Real.sqrt_pos.mpr x0))).mpr
    calc
      ε=(Real.sqrt ε)^2:=(Real.sq_sqrt ep.le).symm
      _=(2*Real.sqrt ε)*(Real.sqrt ε*(1/2)):=by ring
      _≤(2*Real.sqrt ε)*(Real.sqrt ε*Real.sqrt x):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq root.le) (by positivity)
  rw [neg_neg,Real.exp_log r0] at height
  rw [abs_mul,abs_of_pos ep]
  calc
    ε*|w|≤ε*(B+17*(ε*x)^(-(1/2:ℝ))):=mul_le_mul_of_nonneg_left height ep.le
    _=B*ε+17*(ε*(ε*x)^(-(1/2:ℝ))):=by ring
    _≤c30rTod5OriginalExtremeScaleHeightModulus B ε:=by
      unfold c30rTod5OriginalExtremeScaleHeightModulus
      linarith only [term]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_scale_height_modulus_vanishes_at_the_original_zero_scale
#print axioms EMClassification.Tod4.c30rTod5_the_same_extreme_power_height_gives_one_vanishing_scaled_modulus_on_every_actual_buffered_ratio
