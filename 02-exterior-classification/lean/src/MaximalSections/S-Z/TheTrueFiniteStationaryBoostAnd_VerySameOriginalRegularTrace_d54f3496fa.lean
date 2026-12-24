import C30RTod5TheSameTrueOldRegularPositiveHalfGraphPaysTheFullNativeWeakMaximalLawDirectlyFromTheAlreadySolvedPhysicalSection

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The actual stationary boost-plus-rotation on a smooth finite
face has its two true normal slots zero at the same zero-height
trace. Its angular part is genuinely tangent to that old graph,
not obtained by extending an unrelated unit observer. -/
theorem c30rTod5_the_true_original_boost_and_rotation_are_tangent_to_the_same_zero_height_finite_trace_in_its_regular_coordinates
    (T:E→E)(w:V→ℝ)(U:Set V)(Uo:IsOpen U)(k:ℝ)
    (wS:ContDiffOn ℝ ∞ w U)(zero:∀x∈U,x 0=0→w x=0):
    let j:=actualGraphTiltedRepackImmersion w
    (∀x∈U,T (j x) 0=k*x 0 ∧ T (j x) 1=k*w x) →
    ∀x∈U,x 0=0→∃v:V,T (j x)=fderiv ℝ j x v:=by
  intro j slots x hx x0
  let a:=T (j x)
  let v:V:=(actualAxisRepack a).2
  have a0:a 0=0:=by
    change T (j x) 0=0
    rw [(slots x hx).1,x0,mul_zero]
  have a1:a 1=0:=by
    change T (j x) 1=0
    rw [(slots x hx).2,zero x hx x0,mul_zero]
  have v0:v 0=0:=a1
  let c:ℝ→V:=fun s=>x+s • v
  have cS:Continuous c:=continuous_const.add (continuous_id.smul continuous_const)
  have c0:c 0=x:=by simp [c]
  have nh:∀ᶠ s:ℝ in 𝓝 0,c s∈U:=cS.continuousAt (Uo.mem_nhds (c0.symm ▸ hx))
  have ct(s:ℝ):c s 0=0:=by simp [c,x0,v0]
  have ez:(w∘c)=ᶠ[𝓝 (0:ℝ)](fun _=>0):=nh.mono (fun s hs=>zero (c s) hs (ct s))
  have cD:HasDerivAt c v 0:=by
    simpa only [c,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have wd:DifferentiableAt ℝ w x:=(wS.contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)
  have wt:HasFDerivAt w (fderiv ℝ w x) (c 0):=c0.symm ▸ wd.hasFDerivAt
  have zd:HasDerivAt (w∘c) 0 (0:ℝ):=(hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq ez
  have zt:fderiv ℝ w x v=0:=(wt.comp_hasDerivAt 0 cD).unique zd
  refine ⟨v,?_⟩
  rw [actualGraph_same_tilted_repack_immersion_true_differential w x v wd,zt]
  apply actualAxisRepack.injective
  rw [actualAxisRepack.apply_symm_apply]
  exact Prod.ext a0 rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_original_boost_and_rotation_are_tangent_to_the_same_zero_height_finite_trace_in_its_regular_coordinates
