import C30RTod5TheSameActualMeasuredCompactAngularBodyHasItsOwnInjectiveSmoothTrialSpaceInsideTheTruePhysicalL2R2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace EMClassification.Tod4
open Set Function MeasureTheory Topology Filter
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
variable {Y:Type*}[TopologicalSpace Y][CompactSpace Y][Nonempty Y][ChartedSpace Ω Y]

/-- A true compact angular chart owns its classical weak-energy columns
as genuine L² functions. Both columns differentiate the same globally
smooth trial function on the original angular carrier. The zero
extension is forced solely by the compact supports of the two weights. -/
theorem c30rTod5_the_two_weighted_native_coordinate_derivatives_of_one_original_smooth_angular_trial_are_actual_L2_linear_readers
  (e:OpenPartialHomeomorph Y Ω)
  (smooth:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
  (ν:Measure Ω)[IsFiniteMeasureOnCompacts ν]
  (a b:Ω→ℝ)(ac:Continuous a)(bc:Continuous b)
  (ak:HasCompactSupport a)(bk:HasCompactSupport b)
  (as:tsupport a⊆e.target)(bs:tsupport b⊆e.target) :
  let E:=c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y)
  ∃ G:E→ₗ[ℝ]Lp ℝ 2 ν,
    (∀u:E,(G u:Ω→ℝ)=ᵐ[ν](fun x=>
      a x*fderiv ℝ ((u.val:Y→ℝ)∘e.symm) x (1,0)+
      b x*fderiv ℝ ((u.val:Y→ℝ)∘e.symm) x (0,1))) ∧
    ∀u:E,(∀y,u.val y=1)→G u=0 := by
  classical
  intro E
  let f(u:E):Ω→ℝ:=(u.val:Y→ℝ)∘e.symm
  let A(u:E)(x:Ω):ℝ:=a x*fderiv ℝ (f u) x (1,0)+b x*fderiv ℝ (f u) x (0,1)
  let S:=tsupport a∪tsupport b
  have SK:IsCompact S:=ak.union bk
  have SO:S⊆e.target:=union_subset as bs
  have localSmooth(u:E)(x:Ω)(h:x∈e.target):ContDiffAt ℝ ∞ (f u) x:=
    (((show ContMDiff I₂ I₁ ∞ (u.val:Y→ℝ) from u.property) (e.symm x)).comp x
       (smooth.contMDiffAt (e.open_target.mem_nhds h))).contDiffAt
  have zA(x:Ω)(h:x∉S):a x=0:=image_eq_zero_of_notMem_tsupport (fun s=>h (Or.inl s))
  have zB(x:Ω)(h:x∉S):b x=0:=image_eq_zero_of_notMem_tsupport (fun s=>h (Or.inr s))
  have z(u:E)(x:Ω)(h:x∉S):A u x=0:=by simp only [A,zA x h,zB x h,zero_mul,add_zero]
  have cnt(u:E):Continuous (A u):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx:x∈e.target
    · have d:= (localSmooth u x hx).continuousAt_fderiv (by simp)
      have fst:ContinuousAt (fun x:Ω=>fderiv ℝ (f u) x (1,0)) x:=d.clm_apply continuousAt_const
      have snd:ContinuousAt (fun x:Ω=>fderiv ℝ (f u) x (0,1)) x:=d.clm_apply continuousAt_const
      exact (ac.continuousAt.mul fst).add (bc.continuousAt.mul snd)
    · have nn:x∈Sᶜ:=fun h=>hx (SO h)
      have eq:A u=ᶠ[𝓝 x](fun _=>0):=by
        filter_upwards [SK.isClosed.isOpen_compl.mem_nhds nn] with y hy
        exact z u y hy
      exact (continuousAt_congr eq).2 continuous_const.continuousAt
  have supp(u:E):HasCompactSupport (A u):=by
    have inside:Function.support (A u)⊆S:=fun x hx=>by by_contra h;exact hx (z u x h)
    exact SK.of_isClosed_subset isClosed_closure (closure_minimal inside SK.isClosed)
  have mp(u:E):MemLp (A u) 2 ν:=(cnt u).memLp_of_hasCompactSupport (supp u)
  have add(u v:E)(x:Ω):A (u+v) x=A u x+A v x:=by
    by_cases hx:x∈e.target
    · let F:Ω→Ω→L[ℝ]ℝ:=fun y=>fderiv ℝ (f u) y
      let G:Ω→Ω→L[ℝ]ℝ:=fun y=>fderiv ℝ (f v) y
      have sa:(f (u+v))=f u+f v:=rfl
      have hu:HasFDerivAt (f u) (F x) x:=(localSmooth u x hx).differentiableAt (by simp)|>.hasFDerivAt
      have hv:HasFDerivAt (f v) (G x) x:=(localSmooth v x hx).differentiableAt (by simp)|>.hasFDerivAt
      have deriv:fderiv ℝ (f (u+v)) x=F x+G x:=sa.symm ▸ (hu.add hv).fderiv
      change a x*fderiv ℝ (f (u+v)) x (1,0)+b x*fderiv ℝ (f (u+v)) x (0,1)=
        (a x*F x (1,0)+b x*F x (0,1))+(a x*G x (1,0)+b x*G x (0,1))
      simp only [deriv,ContinuousLinearMap.add_apply]
      ring
    · have nh:x∉S:=fun h=>hx (SO h)
      simp only [z _ x nh,add_zero]
  have scale(t:ℝ)(u:E)(x:Ω):A (t • u) x=t*A u x:=by
    by_cases hx:x∈e.target
    · let F:Ω→Ω→L[ℝ]ℝ:=fun y=>fderiv ℝ (f u) y
      have sa:f (t • u)=t • f u:=rfl
      have hu:HasFDerivAt (f u) (F x) x:=(localSmooth u x hx).differentiableAt (by simp)|>.hasFDerivAt
      have deriv:fderiv ℝ (f (t • u)) x=t • F x:=sa.symm ▸ (hu.const_smul t).fderiv
      change a x*fderiv ℝ (f (t • u)) x (1,0)+b x*fderiv ℝ (f (t • u)) x (0,1)=
        t*(a x*F x (1,0)+b x*F x (0,1))
      simp only [deriv,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    · have nh:x∉S:=fun h=>hx (SO h)
      simp only [z _ x nh,mul_zero]
  let G:E→ₗ[ℝ]Lp ℝ 2 ν:=
    { toFun:=fun u=>(mp u).toLp (A u)
      map_add':=by
        intro u v
        apply Lp.ext
        filter_upwards [(mp (u+v)).coeFn_toLp,(mp u).coeFn_toLp,(mp v).coeFn_toLp,
          Lp.coeFn_add ((mp u).toLp (A u)) ((mp v).toLp (A v))] with x h uv vv e
        change _=((mp u).toLp (A u)) x+((mp v).toLp (A v)) x at e
        exact h.trans ((add u v x).trans (e.trans (congrArg₂ (·+·) uv vv)).symm)
      map_smul':=by
        intro t u
        apply Lp.ext
        filter_upwards [(mp (t • u)).coeFn_toLp,(mp u).coeFn_toLp,
          Lp.coeFn_smul t ((mp u).toLp (A u))] with x h uv e
        change _=t*((mp u).toLp (A u)) x at e
        exact h.trans ((scale t u x).trans (e.trans (congrArg (t*·) uv)).symm) }
  refine ⟨G,fun u=>(mp u).coeFn_toLp,?_⟩
  intro u one
  have fu:f u=(fun _=>1):=funext (fun x=>one (e.symm x))
  have r(xx:Ω):A u xx=0:=by
    have hφ:fderiv ℝ (f u) xx=0:=by
      rw [fu]
      have h:(HasFDerivAt (fun _ : Ω=>(1:ℝ)) (0:Ω→L[ℝ]ℝ) xx):=hasFDerivAt_const (1:ℝ) xx
      exact h.fderiv
    simp only [A,hφ,ContinuousLinearMap.zero_apply,mul_zero,add_zero]
  apply Lp.ext
  filter_upwards [(mp u).coeFn_toLp,Lp.coeFn_zero ℝ 2 ν] with x hx ho
  exact hx.trans ((r x).trans ho.symm)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_weighted_native_coordinate_derivatives_of_one_original_smooth_angular_trial_are_actual_L2_linear_readers
