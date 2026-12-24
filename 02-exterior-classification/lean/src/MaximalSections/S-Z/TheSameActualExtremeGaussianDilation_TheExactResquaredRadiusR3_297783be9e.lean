import C30RTod5TheActualUnscaledExtremeTimeMinusDriftLegIsTheTrueVelocityOfItsOwnMovingAngularPathOnEitherOriginalPageR7

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

def c30rTod5ActualExtremeWrittenDilation (ε:ℝ):E→L[ℝ]E:=
  let Q:=c30rTod5CanonicalTravelSlots
  let t:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
  let s:=ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω)
  let r:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp s
  let a:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp s
  Q.symm.toContinuousLinearMap.comp (((ε⁻¹ • t).prod ((ε • r).prod a)).comp Q.toContinuousLinearMap)

theorem c30rTod5_the_true_extreme_dilation_reads_the_same_time_radius_and_fixed_original_angular_columns
    (ε:ℝ)(z:E):
    let Q:=c30rTod5CanonicalTravelSlots
    Q (c30rTod5ActualExtremeWrittenDilation ε z)=(ε⁻¹*(Q z).1,ε*(Q z).2.1,(Q z).2.2):=by
  intro Q
  change Q (Q.symm (ε⁻¹*(Q z).1,ε*(Q z).2.1,(Q z).2.2))=_
  rw [Q.apply_symm_apply]

variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace C][ChartedSpace Ω C]

/-- The actual scaled charged Gaussian event is the actual old one
at its literal dilated time and radius. The model's timelike
time-minus-drift leg therefore retains its uniform physical negative
square, now on the fixed dimensionless comparison radius. -/
theorem c30rTod5_the_same_true_charged_gaussian_at_each_positive_scale_pays_the_original_time_minus_drift_timelike_square
    (g:MetricField M)(J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(i:C)
    (ε m:ℝ)(ep:0<ε)(mp:0<m)(z:E)(w:Ω)
    (rp:0<axisRead 1 z):
    let D:=c30rTod5ActualExtremeWrittenDilation ε
    let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε
    let X₀:=originalChargedScaledCorotatingEvent J i Γ Φ 1
    let r:=axisRead 1 z
    let v₀:=mfderiv NativeSpaceTimeModel STModel X₀ (D z)
      (originalSharpExtremeTimeMinusDriftTangent (ε*r) w)
    let v:=mfderiv NativeSpaceTimeModel STModel X z (originalSharpExtremeTimeMinusDriftTangent r w)
    g (X₀ (D z)) v₀ v₀≤ -m*(ε*r)^2 →
    X z=X₀ (D z) ∧ g (X z) v v≤ -m*r^2:=by
  intro D X X₀ r v₀ v old
  let Q:=c30rTod5CanonicalTravelSlots
  have form(u:E):Q (D u)=(ε⁻¹*(Q u).1,ε*(Q u).2.1,(Q u).2.2):=
    c30rTod5_the_true_extreme_dilation_reads_the_same_time_radius_and_fixed_original_angular_columns ε u
  have comp:X=X₀∘D:=by
    funext u
    change originalChargedScaledCorotatingEvent J i Γ Φ ε u=
      originalChargedScaledCorotatingEvent J i Γ Φ 1 (D u)
    unfold originalChargedScaledCorotatingEvent
    change (let p:=Q u;let r:=ε*p.2.1;let a:=Φ ((chartAt Ω i).symm p.2.2,-Real.log r);
      J (Γ a*r) (p.1/ε-1/r,a))=
      (let p:=Q (D u);let r:=1*p.2.1;let a:=Φ ((chartAt Ω i).symm p.2.2,-Real.log r);
      J (Γ a*r) (p.1/1-1/r,a))
    rw [form]
    simp only [one_mul,div_eq_mul_inv,inv_one,mul_one]
    rw [mul_comm ((Q u).1) ε⁻¹]
  have same:X z=X₀ (D z):=congrFun comp z
  have uq(t:ℝ)(a:Ω):Q.symm (1,t,a)=originalChargedNativePhaseVector (1,t,a):=by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [Q,c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis] <;> rfl
  have vec:D (originalSharpExtremeTimeMinusDriftTangent r w)=ε⁻¹ • originalSharpExtremeTimeMinusDriftTangent (ε*r) w:=by
    change D (originalChargedNativePhaseVector (1,0,-r • w))=ε⁻¹ • originalChargedNativePhaseVector (1,0,-(ε*r) • w)
    rw [←uq,←uq]
    apply Q.injective
    rw [form,Q.apply_symm_apply,map_smul,Q.apply_symm_apply]
    have can:ε⁻¹ * -(ε*r) = -r:=by field_simp [ep.ne'] <;> ring
    simp only [mul_one,mul_zero,Prod.smul_mk,smul_eq_mul,smul_smul,can]
  have nr: -m*(ε*r)^2<0:=mul_neg_of_neg_of_pos (neg_lt_zero.mpr mp) (sq_pos_of_pos (mul_pos ep rp))
  have xS:MDifferentiableAt NativeSpaceTimeModel STModel X₀ (D z):=by
    by_contra hn
    have h:v₀=0:=by
      change (mfderiv NativeSpaceTimeModel STModel X₀ (D z)) _=0
      rw [mfderiv_zero_of_not_mdifferentiableAt hn]
      rfl
    rw [h] at old
    simp only [map_zero,ContinuousLinearMap.zero_apply] at old
    exact (nr.not_ge old)
  have d:MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel (fun z:E=>D z) z:=
    D.differentiableAt.mdifferentiableAt
  have link:v=ε⁻¹ • v₀:=by
    change (mfderiv NativeSpaceTimeModel STModel X z) (originalSharpExtremeTimeMinusDriftTangent r w)=_
    rw [comp,mfderiv_comp_apply z xS d]
    change (mfderiv NativeSpaceTimeModel STModel X₀ (D z))
      ((mfderiv NativeSpaceTimeModel NativeSpaceTimeModel (fun u:E=>D u) z)
        (originalSharpExtremeTimeMinusDriftTangent r w))=_
    let a:=originalSharpExtremeTimeMinusDriftTangent r w
    let b:=originalSharpExtremeTimeMinusDriftTangent (ε*r) w
    let B:=mfderiv NativeSpaceTimeModel STModel X₀ (D z)
    have dmat:(mfderiv NativeSpaceTimeModel NativeSpaceTimeModel (fun u:E=>D u) z : E→L[ℝ]E)=D:=by
      exact mfderiv_eq_fderiv.trans D.fderiv
    have av:(mfderiv NativeSpaceTimeModel NativeSpaceTimeModel (fun u:E=>D u) z a:E)=D a:=
      congrArg (fun F:E→L[ℝ]E=>F a) dmat
    change B (mfderiv NativeSpaceTimeModel NativeSpaceTimeModel (fun u:E=>D u) z a)=ε⁻¹ • B b
    exact (congrArg (fun q:E=>B q) av).trans
      ((congrArg (fun q:E=>B q) vec).trans (B.map_smul ε⁻¹ b))
  refine ⟨same,?_⟩
  rw [same,link]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have H₁:ε⁻¹*ε⁻¹*g (X₀ (D z)) v₀ v₀≤ε⁻¹*ε⁻¹*(-m*(ε*r)^2):=
    mul_le_mul_of_nonneg_left old (mul_nonneg (inv_nonneg.mpr ep.le) (inv_nonneg.mpr ep.le))
  have scal:ε⁻¹*ε⁻¹*(-m*(ε*r)^2)= -m*r^2:=by field_simp [ep.ne'] <;> ring
  rw [scal] at H₁
  simpa only [mul_assoc] using H₁

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_charged_gaussian_at_each_positive_scale_pays_the_original_time_minus_drift_timelike_square
