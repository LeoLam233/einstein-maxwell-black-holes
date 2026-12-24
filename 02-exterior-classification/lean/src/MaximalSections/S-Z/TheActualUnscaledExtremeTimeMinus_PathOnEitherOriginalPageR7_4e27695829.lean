import C30RSeatEndsTheActualUnscaledStationaryExtremeCylinderHasItsOwnTimelikePhysicalTimeMinusRadiusTimesDriftAtEveryAngularLaunchWithItsLiteralCubicErrorForTheEntireErnstFamilyR4
import C30RTod5TheActualExtremeStationarySwitchUsesTheExactOldCorotatingFourColumnsInItsInstalledCylindricalTravelFrame

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel

variable {M C : Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The true negative line in the unscaled extreme cylinder is the
velocity of its own moving angular path. The logarithmic phase
remains in the same Gaussian generator. Reflecting the sign of the
material clock does not change the physical squared length. -/
theorem c30rTod5_the_actual_unscaled_extreme_timelike_line_is_the_velocity_of_its_true_corotating_path_in_each_original_time_orientation
    (g:MetricField M)(j:ℝ→ℝ×C→M)
    (Γ:C→ℝ)(Φ:C×ℝ→C)(W:∀y:C,TangentSpace I₂ y)
    (zero:∀y,Φ (y,0)=y)(integral:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)
    (i y:C)(ys:y∈(chartAt Ω i).source)(r σ:ℝ)(ss:σ^2=1):
    let e:=chartAt Ω i
    let q:=originalChargedNativePhaseVector (0,r,e y)
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ 1
    let w:Ω:=mfderiv I₂ I₂ e y (W y)
    let v:=originalSharpExtremeTimeMinusDriftTangent r w
    let b:=mfderiv NativeSpaceTimeModel STModel X q v
    let c (t:ℝ):M:=
      let a:=Φ (Φ (y,-(σ*r)*t),-Real.log r)
      j (Γ a*r) (σ*t-1/r,a)
    g (X q) b b<0 → g (c 0) (velocity c 0) (velocity c 0)<0:=by
  classical
  intro e q X w v b c neg
  have xd:MDifferentiableAt NativeSpaceTimeModel STModel X q:=by
    by_contra hn
    have zz:b=0:=by change mfderiv NativeSpaceTimeModel STModel X q v=0;rw [mfderiv_zero_of_not_mdifferentiableAt hn];rfl
    simpa only [zz,map_zero,ContinuousLinearMap.zero_apply,lt_irrefl] using neg
  let φ (s:ℝ):C:=Φ (y,s)
  let ξ:ℝ→Ω:=e∘φ
  have φD:=integral y 0
  have φ₀:φ 0=y:=zero y
  have es:MDifferentiableAt I₂ I₂ e (φ 0):=by
    rw [φ₀]
    exact ((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)).contMDiffAt (e.open_source.mem_nhds ys)).mdifferentiableAt (by simp)
  have ξd:DifferentiableAt ℝ ξ 0:=mdifferentiableAt_iff_differentiableAt.mp (es.comp 0 φD.mdifferentiableAt)
  have cl:fderiv ℝ ξ 0 (1:ℝ)=w:=by
    have hd:=mfderiv_comp_apply 0 es φD.mdifferentiableAt (1:ℝ)
    have vel : (mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=W y:=by
      have h := DFunLike.congr_fun (integral y 0).mfderiv (1:ℝ)
      change mfderiv RModel I₂ φ 0 (1:ℝ)=(1:ℝ) • W (Φ (y,0)) at h
      have h' : (mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=(W (Φ (y,0)):Ω):=by
        simpa only [one_smul] using h
      exact h'.trans (congrArg (fun x:C=>(W x:Ω)) (zero y))
    have hξ : fderiv ℝ ξ 0 (1:ℝ)=(mfderiv RModel I₂ ξ 0 (1:ℝ):Ω):=by
      rw [mfderiv_eq_fderiv] <;> rfl
    change (mfderiv RModel I₂ ξ 0 (1:ℝ):Ω) =
      (mfderiv I₂ I₂ e (φ 0) ((mfderiv RModel I₂ φ 0 (1:ℝ)):Ω):Ω) at hd
    have hv : (mfderiv I₂ I₂ e (φ 0) ((mfderiv RModel I₂ φ 0 (1:ℝ)):Ω):Ω) =
        (mfderiv I₂ I₂ e (φ 0) (W y):Ω) :=
      congrArg (fun u:Ω=>(mfderiv I₂ I₂ e (φ 0) u:Ω)) vel
    have hw : (mfderiv I₂ I₂ e (φ 0) (W y):Ω)=w:=
      congrArg (fun t:C=>(mfderiv I₂ I₂ e t (W y):Ω)) φ₀
    exact hξ.trans (hd.trans (hv.trans hw))
  have pD:HasDerivAt (fun t:ℝ=>ξ (-(σ*r)*t)) ((-(σ*r)) • w) 0:=by
    have hh:HasDerivAt (fun t:ℝ=>-(σ*r)*t) (-(σ*r)) 0:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-(σ*r))
    have xD:HasFDerivAt ξ (fderiv ℝ ξ 0) (-(σ*r)*0):=by simpa only [mul_zero] using ξd.hasFDerivAt
    have z: (fderiv ℝ ξ 0) (-(σ*r))=(-(σ*r)) • w:=by
      have h:=(fderiv ℝ ξ 0).map_smul (-(σ*r)) (1:ℝ)
      rw [smul_eq_mul,mul_one,cl] at h
      exact h
    rw [←z]
    exact xD.comp_hasDerivAt 0 hh
  let L:ℝ×ℝ×Ω→L[ℝ]E:=c30rTod5CanonicalTravelSlots.symm
  have Lread:∀p:ℝ×ℝ×Ω,L p=originalChargedNativePhaseVector p:=by
    intro p
    apply PiLp.ext
    intro i₀
    fin_cases i₀ <;> simp [L,c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis] <;> rfl
  have unL:∀p:ℝ×ℝ×Ω,originalLinearPhaseReading (L p)=p:=by
    intro p
    change c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm p)=p
    exact c30rTod5CanonicalTravelSlots.apply_symm_apply p
  let a(t:ℝ):E:=L (σ*t,r,ξ (-(σ*r)*t))
  have a₀:a 0=q:=by
    change L (σ*0,r,e (φ (-(σ*r)*0)))=q
    rw [mul_zero,mul_zero,φ₀,Lread]
  have Aq:HasDerivAt a (σ • v) 0:=by
    have col:L (σ,0,-(σ*r) • w)=σ • v:=by
      change L (σ,0,-(σ*r) • w)=σ • originalChargedNativePhaseVector (1,0,-r • w)
      rw [←Lread (1,0,-r • w),←map_smul]
      congr 1
      simp only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,smul_smul,mul_neg]
    have sD:HasDerivAt (fun t:ℝ=>σ*t) σ 0:=by simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul σ
    rw [←col]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (sD.prodMk ((hasDerivAt_const 0 r).prodMk pD))
  have Yc:ContinuousAt (fun t:ℝ=>φ (-(σ*r)*t)) 0:=by
    have cd:ContinuousAt (fun t:ℝ=>-(σ*r)*t) 0:=by fun_prop
    exact ((show ContinuousAt φ (-(σ*r)*0) from by simpa only [mul_zero] using φD.mdifferentiableAt.continuousAt)).comp cd
  have yy:∀ᶠ t:ℝ in 𝓝 0,φ (-(σ*r)*t)∈e.source:=
    Yc (e.open_source.mem_nhds (by change φ (-(σ*r)*0)∈e.source;rw [mul_zero,φ₀];exact ys))
  have germ:c=ᶠ[𝓝 0] X∘a:=by
    filter_upwards [yy] with t ht
    change c t=originalChargedScaledCorotatingEvent j i Γ Φ 1 (L (σ*t,r,ξ (-(σ*r)*t)))
    unfold originalChargedScaledCorotatingEvent
    rw [unL]
    dsimp only [ξ,Function.comp_apply,one_mul,div_one]
    rw [e.left_inv ht]
    simp only [c,φ,one_mul,div_one]
  have xa:MDifferentiableAt NativeSpaceTimeModel STModel X (a 0):=a₀.symm ▸ xd
  have vv:velocity c 0=σ • b:=by
    change mfderiv RModel STModel c 0 (1:ℝ)=_
    rw [germ.mfderiv_eq,mfderiv_comp 0 xa Aq.differentiableAt.mdifferentiableAt]
    change mfderiv NativeSpaceTimeModel STModel X (a 0) (mfderiv RModel NativeSpaceTimeModel a 0 (1:ℝ))=_
    rw [mfderiv_eq_fderiv,Aq.hasFDerivAt.fderiv]
    change mfderiv NativeSpaceTimeModel STModel X (a 0) ((1:ℝ) • (σ • v))=_
    rw [one_smul,a₀]
    exact (mfderiv NativeSpaceTimeModel STModel X q).map_smul σ v
  have atZero:c 0=X q:=germ.eq_of_nhds.trans (congrArg X a₀)
  rw [atZero,vv]
  have law:g (X q) (σ • b) (σ • b)=g (X q) b b:=by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    calc
      σ*(σ*g (X q) b b)=σ^2*g (X q) b b:=by ring
      _=g (X q) b b:=by rw [ss,one_mul]
  rwa [law]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_unscaled_extreme_timelike_line_is_the_velocity_of_its_true_corotating_path_in_each_original_time_orientation
