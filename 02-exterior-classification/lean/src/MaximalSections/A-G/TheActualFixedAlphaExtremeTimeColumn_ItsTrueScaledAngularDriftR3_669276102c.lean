import C30RTod5TheOriginalExtremeFixedAlphaChangeHasAnActualSmoothLocalInverseAndExactTimeAndRadiusAxesR3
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
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- After the true fixed-alpha change the physical time leg is the
canonical material time leg minus its original scaled angular drift.
This reads the actual derivative of the same local rechart at any
time, rather than inserting a separately named comparison vector. -/
theorem c30rTod5_the_real_fixed_alpha_extreme_time_column_has_exactly_its_original_scaled_corotating_tangent
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(W:∀y:C,TangentSpace I₂ y)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flow:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) W)(z:E):
    let Q:=c30rTod5CanonicalTravelSlots
    let u:=Q z
    let β:=Φ (a.symm u.2.2,-(u.2.1*u.1))
    let F:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let v:Ω:=mfderiv I₂ I₂ a β (W β)
    β∈a.source→DifferentiableAt ℝ F z→
    fderiv ℝ F z (eAxis 0)=originalSharpExtremeTimeMinusDriftTangent u.2.1 v:=by
  intro Q u β F v βa fd
  let φ:=fun t:ℝ=>Φ (β,t)
  let ξ:=a ∘ φ
  have φD:=flow β 0
  have φ₀:φ 0=β:=zero β
  have as':MDifferentiableAt I₂ I₂ a (φ 0):=by
    rw [φ₀]
    exact (as.contMDiffAt (a.open_source.mem_nhds βa)).mdifferentiableAt (by simp)
  have ξD:DifferentiableAt ℝ ξ 0:=mdifferentiableAt_iff_differentiableAt.mp (as'.comp 0 φD.mdifferentiableAt)
  have xi:(fderiv ℝ ξ 0) (1:ℝ)=v:=by
    have hh:=DFunLike.congr_fun φD.mfderiv (1:ℝ)
    change (mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=(1:ℝ) • W (Φ (β,0)) at hh
    have vel:(mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=W β:=by
      have k:(mfderiv RModel I₂ φ 0 (1:ℝ):Ω)=(W (Φ (β,0)):Ω):=by
        simpa only [one_smul] using hh
      exact k.trans (congrArg (fun y:C=>(W y:Ω)) (zero β))
    have e:=mfderiv_comp_apply 0 as' φD.mdifferentiableAt (1:ℝ)
    change (mfderiv RModel I₂ ξ 0 (1:ℝ):Ω)=
      (mfderiv I₂ I₂ a (φ 0) ((mfderiv RModel I₂ φ 0 (1:ℝ)):Ω):Ω) at e
    have xread : fderiv ℝ ξ 0 (1:ℝ)=(mfderiv RModel I₂ ξ 0 (1:ℝ):Ω):=by
      rw [mfderiv_eq_fderiv] <;> rfl
    have vread : (mfderiv I₂ I₂ a (φ 0) ((mfderiv RModel I₂ φ 0 (1:ℝ)):Ω):Ω)=
          (mfderiv I₂ I₂ a (φ 0) (W β):Ω):=
      congrArg (fun u:Ω=>(mfderiv I₂ I₂ a (φ 0) u:Ω)) vel
    have tread : (mfderiv I₂ I₂ a (φ 0) (W β):Ω)=v:=
      congrArg (fun q:C=>(mfderiv I₂ I₂ a q (W β):Ω)) φ₀
    exact xread.trans (e.trans (vread.trans tread))
  have xid:HasDerivAt (fun s:ℝ=>ξ (-u.2.1*s)) (-u.2.1 • v) 0:=by
    have da:HasDerivAt (fun s:ℝ=>-u.2.1*s) (-u.2.1) 0:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-u.2.1)
    have dx:HasFDerivAt ξ (fderiv ℝ ξ 0) (-u.2.1*0):=by simpa only [mul_zero] using ξD.hasFDerivAt
    have l:(fderiv ℝ ξ 0) (-u.2.1)=(-u.2.1) • v:=by
      have r:=(fderiv ℝ ξ 0).map_smul (-u.2.1) (1:ℝ)
      rw [smul_eq_mul,mul_one,xi] at r
      exact r
    rw [←l]
    exact dx.comp_hasDerivAt 0 da
  let A:ℝ→E:=fun x=>Q.symm (u.1+x,u.2.1,u.2.2)
  have A₀:A 0=z:=by
    change Q.symm (u.1+0,u.2.1,u.2.2)=z
    rw [add_zero]
    calc
      _=Q.symm u:=rfl
      _=z:=Q.symm_apply_apply z
  have unit:Q.symm (1,0,(0:Ω))=eAxis 0:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Q,c30rTod5CanonicalTravelSlots,eAxis] <;> rfl
  have ad:HasDerivAt A (eAxis 0) 0:=by
    rw [←unit]
    exact Q.symm.hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id (0:ℝ)).const_add u.1).prodMk ((hasDerivAt_const 0 u.2.1).prodMk (hasDerivAt_const 0 u.2.2)))
  have trueF:(F∘A)=fun s:ℝ=>Q.symm (u.1+s,u.2.1,ξ (-u.2.1*s)):=by
    funext s
    change Q.symm ((Q (A s)).1,(Q (A s)).2.1,a (Φ (a.symm (Q (A s)).2.2,(-1)*((Q (A s)).2.1*(Q (A s)).1))))=_
    rw [show Q (A s)=(u.1+s,u.2.1,u.2.2) from Q.apply_symm_apply _]
    change Q.symm (u.1+s,u.2.1,a (Φ (a.symm u.2.2,(-1)*(u.2.1*(u.1+s)))))=_
    rw [show (-1:ℝ)*(u.2.1*(u.1+s))= -(u.2.1*u.1)+(-u.2.1)*s by ring,add]
    rfl
  have dF:HasFDerivAt F (fderiv ℝ F z) (A 0):=A₀.symm ▸ fd.hasFDerivAt
  have df:=dF.comp_hasDerivAt 0 ad
  rw [trueF] at df
  have dA:=Q.symm.hasFDerivAt.comp_hasDerivAt 0
    (((hasDerivAt_id (0:ℝ)).const_add u.1).prodMk ((hasDerivAt_const 0 u.2.1).prodMk xid))
  have data:=df.unique dA
  rw [data]
  change Q.symm (1,0,-u.2.1 • v)=originalChargedNativePhaseVector (1,0,-u.2.1 • v)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Q,c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_fixed_alpha_extreme_time_column_has_exactly_its_original_scaled_corotating_tangent
