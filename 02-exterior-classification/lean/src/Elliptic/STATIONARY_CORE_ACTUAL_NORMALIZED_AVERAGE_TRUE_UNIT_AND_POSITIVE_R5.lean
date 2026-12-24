import TOD4_STATIONARY_CORE_ACTUAL_AVERAGE_USES_SAME_CUTOFF_DERIVATIVE_WEIGHT_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
namespace EMClassification.Tod4
noncomputable section

/-- Normalizing the true compact stationary interval to [0,1]
does not alter the integral or its generator receipt. The same
average is positive on the original tested future directions. -/
theorem actualStationary_normalized_true_core_average_unit_and_temporal
    {M : Type*} (φ : StationaryFlow M) (W : M→ℝ) (p : M) (H : ℝ) (H0 : 0<H)
    (lineC : Continuous (fun s : ℝ=>W (φ.eval s p)))
    (low : W (φ.eval (-H) p)=0) (high : W (φ.eval H p)=1)
    (V : SpaceTimeModel×ℝ→ℝ) (η : ℝ→ℝ) (U : Set SpaceTimeModel) (O : IsOpen U)
    (x T : SpaceTimeModel) (X : x∈U) (a : ℝ→SpaceTimeModel)
    (a0 : a 0=x) (aD : HasDerivAt a T 0)
    (VC : ∀ y∈U,∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ V (y,t))
    (ηC : ContDiff ℝ ∞ η)
    (η0 : ∀ t∈Icc (0:ℝ) 1,0≤deriv η (V (x,t)))
    (read : ∀ᶠ r in 𝓝 (0:ℝ),∀ t∈Icc (0:ℝ) 1,
      η (V (a r,t))=W (φ.eval (-H+2*H*t) (φ.eval r p))) :
    let f := fun y : SpaceTimeModel=>∫ t in (0:ℝ)..1,2*H*η (V (y,t))
    (fderiv ℝ f x) T=1 ∧
    ∀ v : SpaceTimeModel,(∀ t∈Icc (0:ℝ) 1,0<gncActualParametricLeftFDeriv V (x,t) v)→
      0<(fderiv ℝ f x) v := by
  intro f
  let η' := fun z=>2*H*η z
  let K := η'∘V
  have C : ContDiff ℝ ∞ η' := contDiff_const.mul ηC
  have KC (y : SpaceTimeModel) (Y : y∈U) (t : ℝ) (T0 : t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ K (y,t) := C.contDiffAt.comp _ (VC y Y t T0)
  have D : HasFDerivAt f (fderiv ℝ f x) x :=
    (gnc_actual_smooth_parameter_integral_first_fderiv K U O KC x X).differentiableAt.hasFDerivAt
  have J : (f∘a)=ᶠ[𝓝 (0:ℝ)] (fun r : ℝ=>∫ s in -H..H,W (φ.eval s (φ.eval r p))) := by
    filter_upwards [read] with r R
    change (∫ t in (0:ℝ)..1,2*H*η (V (a r,t)))=_
    have E : (∫ t in (0:ℝ)..1,η (V (a r,t)))=
        ∫ t in (0:ℝ)..1,W (φ.eval (-H+2*H*t) (φ.eval r p)) :=
      intervalIntegral.integral_congr (fun t T'=>R t (by simpa only [uIcc_of_le zero_le_one] using T'))
    rw [intervalIntegral.integral_const_mul,E]
    have A := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
      (fun s=>W (φ.eval s (φ.eval r p))) (2*H) (-H)
    simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,show -H+2*H=H by ring] using A
  have unit := actualStationary_same_core_average_generator_component_one
    φ W p H lineC low high f (fderiv ℝ f x) x T a a0 aD D J
  refine ⟨unit,?_⟩
  have W0 (t : ℝ) (T0 : t∈Icc (0:ℝ) 1) : 0≤deriv η' (V (x,t)) := by
    have ηAt : ContDiffAt ℝ ∞ η (V (x,t)) := ηC.contDiffAt
    have Qη : HasDerivAt η (deriv η (V (x,t))) (V (x,t)) :=
      (ηAt.differentiableAt (by simp)).hasDerivAt
    have Q := Qη.const_mul (2*H)
    change HasDerivAt η' (2*H*deriv η (V (x,t))) (V (x,t)) at Q
    rw [Q.deriv]
    exact mul_nonneg (by positivity) (η0 t T0)
  exact actualStationary_same_average_temporal_from_actual_cutoff_and_tube
    V η' U O x T X VC C W0 unit

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualStationary_normalized_true_core_average_unit_and_temporal