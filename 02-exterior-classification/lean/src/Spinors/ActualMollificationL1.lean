import integration_tod3.SpinActualScheffe
import integration_tod3.SpinActualWeakMollifies
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Compact positive normalized kernels on the actual chart preserve
mass and converge in real L¹, including for the signed spinor
coordinates. Only the L¹ regularity of the weak coefficients is used. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem normalized_mollification_L1_ae {φ : ℕ→ContDiffBump (0 : E)} {K : ℝ} {u : E→ℝ}
    (R : Tendsto (fun n=>(φ n).rOut) atTop (𝓝 0))
    (r : ∀ n,(φ n).rOut≤K*(φ n).rIn) (i : Integrable u μ) :
    ∀ᵐ x ∂μ,Tendsto (fun n=>realMollification μ ((φ n).normed μ) u x) atTop (𝓝 (u x)) := by
  have L := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ:=μ) R (Eventually.of_forall r) i.locallyIntegrable
  simpa only [realMollification_read,convolution_lsmul_swap,smul_eq_mul] using L

theorem normalized_mollification_integrable (φ : ContDiffBump (0 : E)) {u : E→ℝ}
    (i : Integrable u μ) :
    Integrable (realMollification μ (φ.normed μ) u) μ :=
  i.integrable_convolution (lsmul ℝ ℝ) (φ.integrable_normed (μ:=μ))

theorem normalized_mollification_mass (φ : ContDiffBump (0 : E)) {u : E→ℝ}
    (i : Integrable u μ) :
    (∫ x,realMollification μ (φ.normed μ) u x ∂μ)=∫ x,u x ∂μ := by
  rw [realMollification,integral_convolution (lsmul ℝ ℝ) i (φ.integrable_normed (μ:=μ)),
    φ.integral_normed]
  simp only [lsmul_apply,smul_eq_mul,mul_one]

theorem normalized_mollification_positive_L1
    {φ : ℕ→ContDiffBump (0 : E)} {K : ℝ} {u : E→ℝ}
    (R : Tendsto (fun n=>(φ n).rOut) atTop (𝓝 0))
    (r : ∀ n,(φ n).rOut≤K*(φ n).rIn) (i : Integrable u μ) (p : ∀ x,0≤u x) :
    Tendsto (fun n=>∫ x,|realMollification μ ((φ n).normed μ) u x-u x| ∂μ) atTop (𝓝 0) := by
  have P (n : ℕ) : ∀ᵐ x ∂μ,0≤realMollification μ ((φ n).normed μ) u x := by
    apply ae_of_all
    intro x
    rw [realMollification_read]
    exact integral_nonneg (fun y=>mul_nonneg ((φ n).nonneg_normed (μ:=μ) (x-y)) (p y))
  have M : Tendsto (fun n=>∫ x,realMollification μ ((φ n).normed μ) u x ∂μ) atTop (𝓝 (∫ x,u x ∂μ)) := by
    refine tendsto_const_nhds.congr (fun n=>?_ )
    exact (normalized_mollification_mass (φ n) i).symm
  exact actual_scheffe_L1 _ u (fun n=>normalized_mollification_integrable (φ n) i) i
    P (ae_of_all _ p) (normalized_mollification_L1_ae R r i) M

omit [FiniteDimensional ℝ E] [HasContDiffBump E] [μ.IsAddHaarMeasure] in
theorem real_mollification_sub {u v ρ : E→ℝ} (ρC : ContDiff ℝ ∞ ρ) (ρS : HasCompactSupport ρ)
    (uI : Integrable u μ) (vI : Integrable v μ) (x : E) :
    realMollification μ ρ (u-v) x =
      realMollification μ ρ u x-realMollification μ ρ v x := by
  have test := reflected_kernel_test ρ ρC ρS x
  have U := test.integrable_mul (uI.locallyIntegrable.locallyIntegrableOn _)
  have V := test.integrable_mul (vI.locallyIntegrable.locallyIntegrableOn _)
  simp only [realMollification_read,Pi.sub_apply,mul_sub]
  exact integral_sub U V

theorem normalized_mollification_signed_L1
    {φ : ℕ→ContDiffBump (0 : E)} {K : ℝ} {u : E→ℝ}
    (R : Tendsto (fun n=>(φ n).rOut) atTop (𝓝 0))
    (r : ∀ n,(φ n).rOut≤K*(φ n).rIn) (i : Integrable u μ) :
    Tendsto (fun n=>∫ x,|realMollification μ ((φ n).normed μ) u x-u x| ∂μ) atTop (𝓝 0) := by
  let p := fun x=>max (u x) 0
  let m := fun x=>max (-u x) 0
  have pp (x : E) : 0≤p x := le_max_right _ _
  have pm (x : E) : 0≤m x := le_max_right _ _
  have split (x : E) : u x=p x-m x := by
    by_cases h : 0≤u x
    · simp only [p,m,max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · have w := le_of_not_ge h
      simp only [p,m,max_eq_right w,max_eq_left (neg_nonneg.mpr w),zero_sub,neg_neg]
  have PI : Integrable p μ := i.norm.mono'
    (i.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ (fun x=>by
      simp only [Real.norm_eq_abs,abs_of_nonneg (pp x)]
      exact max_le (le_abs_self _) (abs_nonneg _)))
  have MI : Integrable m μ := i.norm.mono'
    (i.aemeasurable.neg.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ (fun x=>by
      simp only [Real.norm_eq_abs,abs_of_nonneg (pm x)]
      exact max_le (neg_le_abs _) (abs_nonneg _)))
  have PU := normalized_mollification_positive_L1 R r PI pp
  have MU := normalized_mollification_positive_L1 R r MI pm
  have lim := PU.add MU
  rw [add_zero] at lim
  apply squeeze_zero _ _ lim
  · intro n
    exact integral_nonneg (fun _=>abs_nonneg _)
  · intro n
    let ρ := (φ n).normed μ
    have ρC : ContDiff ℝ ∞ ρ := (φ n).contDiff_normed
    have ρS : HasCompactSupport ρ := by
      change IsCompact (tsupport ((φ n).normed μ))
      rw [(φ n).tsupport_normed_eq]
      exact isCompact_closedBall _ _
    have Eq : u=p-m := funext split
    have Read (x : E) : realMollification μ ρ u x=
        realMollification μ ρ p x-realMollification μ ρ m x := by
      rw [Eq,real_mollification_sub ρC ρS PI MI]
    let dp := fun x=>realMollification μ ρ p x-p x
    let dm := fun x=>realMollification μ ρ m x-m x
    have Ip : Integrable dp μ := (normalized_mollification_integrable (φ n) PI).sub PI
    have Im : Integrable dm μ := (normalized_mollification_integrable (φ n) MI).sub MI
    change (∫ x,|realMollification μ ρ u x-u x| ∂μ)≤(∫ x,|dp x| ∂μ)+(∫ x,|dm x| ∂μ)
    have hx (x : E) : realMollification μ ρ u x-u x=dp x-dm x := by
      rw [Read,split]
      simp only [dp,dm]
      ring
    simp_rw [hx]
    rw [←integral_add Ip.abs Im.abs]
    exact integral_mono (Ip.sub Im).abs (Ip.abs.add Im.abs)
      (fun x=>by simpa only [abs_neg,sub_eq_add_neg] using abs_add_le (dp x) (-dm x))

#print axioms normalized_mollification_L1_ae
#print axioms normalized_mollification_signed_L1
end
end EMClassification.Tod3.SpinWeak

