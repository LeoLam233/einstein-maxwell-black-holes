import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.Monoid

open Set Function MeasureTheory Topology
open scoped Topology Manifold ContDiff NNReal
namespace EMClassification.Tod4
noncomputable section
set_option autoImplicit false

variable {Y:Type*}[TopologicalSpace Y][CompactSpace Y][Nonempty Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace (ℝ×ℝ) Y]
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "I₁" => 𝓘(ℝ,ℝ)

def c30rTod5ActualSmoothAngularTrialFunctions : Submodule ℝ C(Y,ℝ) where
  carrier:={f|ContMDiff I₂ I₁ ∞ (f:Y→ℝ)}
  zero_mem':=contMDiff_const
  add_mem':=fun hf hg=>hf.add hg
  smul_mem':=fun t f hf=>(contMDiff_const : ContMDiff I₂ I₁ ∞ (fun _ : Y=>t)).smul hf

def c30rTod5ActualMeasuredAngularTrialMap (μ:Measure Y) [IsFiniteMeasure μ] :
    (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))→ₗ[ℝ]Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp
    (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y)).subtype

abbrev C30RTod5ActualMeasuredAngularTrial (μ:Measure Y) [IsFiniteMeasure μ] :=
  LinearMap.range (c30rTod5ActualMeasuredAngularTrialMap μ)

/-- This is the actual smooth scalar space with the norm of the original
physical angular measure. It is not the supremum norm on the coordinate
rooms or an unrelated quotient of piecewise-defined test functions. -/
theorem c30rTod5_the_original_compact_measured_angle_pays_the_true_L2_smooth_trial_space_and_its_actual_constant_one
  (μ:Measure Y)[IsFiniteMeasure μ][μ.IsOpenPosMeasure] :
  let E:=C30RTod5ActualMeasuredAngularTrial μ
  ∃(A:E→ₗᵢ[ℝ]Lp ℝ 2 μ)
    (R:E≃ₗ[ℝ](c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y)))(one:E),
    (∀v,A v=(v:Lp ℝ 2 μ)) ∧ (∀v,ContMDiff I₂ I₁ ∞ ((R v).val:Y→ℝ)) ∧
    (∀v,((A v):Y→ℝ)=ᵐ[μ]((R v).val:Y→ℝ)) ∧ one≠0 ∧ ∀y,(R one).val y=1 := by
  classical
  intro E
  let B:=c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y)
  let J:=c30rTod5ActualMeasuredAngularTrialMap μ
  have inj:Injective J:=
    (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) μ).comp Subtype.val_injective
  let L:B≃ₗ[ℝ]E:=LinearEquiv.ofInjective J inj
  let A:E→ₗᵢ[ℝ]Lp ℝ 2 μ:={toLinearMap:=(LinearMap.range J).subtype,norm_map':=fun _=>rfl}
  let u:B:=⟨ContinuousMap.const Y (1:ℝ),contMDiff_const⟩
  let one:E:=L u
  have back(v:E):J (L.symm v)=(v:Lp ℝ 2 μ):=
    congrArg (Subtype.val:E→Lp ℝ 2 μ) (L.apply_symm_apply v)
  have nz:B:=u
  refine ⟨A,L.symm,one,fun _=>rfl,fun v=>(L.symm v).property,?_,?_,?_⟩
  · intro v
    change ((v:Lp ℝ 2 μ):Y→ℝ)=ᵐ[μ]((L.symm v).val:Y→ℝ)
    rw [←back v]
    exact ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (L.symm v).val
  · intro q
    have h:u=0:=L.injective (q.trans (L.map_zero).symm)
    obtain ⟨y⟩:= ‹Nonempty Y›
    have e:=congrArg (fun v:B=>v.val y) h
    change (1:ℝ)=0 at e
    exact one_ne_zero e
  · intro y
    change (L.symm (L u)).val y=1
    rw [L.symm_apply_apply]
    rfl
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_compact_measured_angle_pays_the_true_L2_smooth_trial_space_and_its_actual_constant_one
