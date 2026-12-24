import C30RTod5TheFourTrueWrittenAngularMetricCoefficientsGiveSmoothnessOfTheEntireNativeBilinearCapScreenR4
import integration_tod3.SpinActualSphericalCollarPolarReferenceIsSmoothInBothNativeDirections
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.SpinObstruction
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "Iₙ" => 𝓘(ℝ,V)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "IG" => 𝓘(ℝ,SpaceModel)

variable {Y:Type*}[TopologicalSpace Y][ChartedSpace V Y]
 [Fact (Module.finrank ℝ SpaceModel=2+1)]

/-- The intrinsic cap metric on the actual ADM unit angle is the
ambient Euclidean metric pulled back by the genuine sphere inclusion.
The lift of the angle to the end roster changes no physical tangent. -/
def c30rTod5ActualOuterIntrinsicRoundGram (F:Y→ActualEndUnitSphere) (y:Y) :
    TangentSpace Iₙ y→L[ℝ]TangentSpace Iₙ y→L[ℝ]ℝ:=
  by
    change V→L[ℝ]V→L[ℝ]ℝ
    let d : V→L[ℝ]SpaceModel := mfderiv Iₙ IG (fun w=> (F w).val) y
    exact (innerSL ℝ : SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ).bilinearComp d d

theorem c30rTod5_the_native_round_outer_screen_is_smooth_strictly_positive_and_is_the_same_cartesian_radial_split
    (F:Y≃ₜActualEndUnitSphere)
    (fs:ContMDiff Iₙ (𝓡 2) ∞ F)(fi:ContMDiff (𝓡 2) Iₙ ∞ F.symm)
    (e:OpenPartialHomeomorph Y Ω)
    (es:ContMDiffOn Iₙ I₂ ∞ e e.source)
    (ei:ContMDiffOn I₂ Iₙ ∞ e.symm e.target) :
    let n:=fun z:Ω=>(F (e.symm z)).val
    let L:=fun z:Ω=>fderiv ℝ n z
    let γ:=fun z:Ω=> (innerSL ℝ : SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ).bilinearComp (L z) (L z)
    ContDiffOn ℝ ∞ γ e.target ∧
    ∀ z∈e.target,
       (∀ u v:Ω,γ z u v=γ z v u) ∧ (∀u:Ω,u≠0→0<γ z u u) ∧
       (∀u:Ω,inner ℝ (n z) (L z u)=0) ∧
       (∀u v:Ω,c30rTod5ActualOuterIntrinsicRoundGram F (e.symm z)
          (mfderiv I₂ Iₙ e.symm z u) (mfderiv I₂ Iₙ e.symm z v)=γ z u v) ∧
       ∀ r:ℝ,∀u v:ℝ×Ω,
         let g:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,z)
         inner ℝ (g u) (g v)=u.1*v.1+r^2*γ z u.2 v.2 :=by
  intro n L γ
  let j := fun w:Y=>(F w).val
  have cs:ContMDiff (𝓡 2) IG ∞ (Subtype.val:ActualEndUnitSphere→SpaceModel):=contMDiff_coe_sphere
  have js:ContMDiff Iₙ IG ∞ j:=cs.comp fs
  have ns:ContDiffOn ℝ ∞ n e.target:=contMDiffOn_iff_contDiffOn.mp (js.comp_contMDiffOn ei)
  have dS:ContDiffOn ℝ ∞ L e.target:=ns.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have coeff (u v:Ω):ContDiffOn ℝ ∞ (fun z=>γ z u v) e.target:=by
    change ContDiffOn ℝ ∞ (fun z=> (innerSL ℝ) (L z u) (L z v)) e.target
    exact ((innerSL ℝ).contDiff.comp_contDiffOn (dS.clm_apply contDiffOn_const)).clm_apply
      (dS.clm_apply contDiffOn_const)
  refine ⟨c30rTod5_a_smooth_four_slot_original_angular_metric_is_smooth_as_its_actual_cap_bilinear_form γ e.target
    (coeff _ _) (coeff _ _) (coeff _ _) (coeff _ _),?_⟩
  intro z Z
  let y:=e.symm z
  have ea:y∈e.source:=e.map_target Z
  have idf:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 z] id:=
    (e.open_target.eventually_mem Z).mono (fun p P=>e.right_inv P)
  have ds:MDifferentiableAt I₂ Iₙ e.symm z:=
    (ei.contMDiffAt (e.open_target.mem_nhds Z)).mdifferentiableAt (by simp)
  have dt:MDifferentiableAt Iₙ I₂ e y:=
    (es.contMDiffAt (e.open_source.mem_nhds ea)).mdifferentiableAt (by simp)
  have Dinv:Injective (mfderiv I₂ Iₙ e.symm z):=by
    have r₀:=idf.mfderiv_eq (I:=I₂) (I':=I₂)
    rw [mfderiv_id] at r₀
    intro u v E
    have u₀:= (mfderiv_comp_apply z dt ds u).symm.trans (DFunLike.congr_fun r₀ u)
    have v₀:= (mfderiv_comp_apply z dt ds v).symm.trans (DFunLike.congr_fun r₀ v)
    change (mfderiv Iₙ I₂ e y) ((mfderiv I₂ Iₙ e.symm z) u)=u at u₀
    change (mfderiv Iₙ I₂ e y) ((mfderiv I₂ Iₙ e.symm z) v)=v at v₀
    exact u₀.symm.trans ((congrArg (mfderiv Iₙ I₂ e y) E).trans v₀)
  have Fj:Injective (mfderiv Iₙ (𝓡 2) F y):=by
    have r₀:(F.symm∘F:Y→Y)=id:=funext F.symm_apply_apply
    have H:=mfderiv_comp y (fi.contMDiffAt.mdifferentiableAt (by simp)) (fs.contMDiffAt.mdifferentiableAt (by simp))
    rw [r₀,mfderiv_id] at H
    intro u v U
    have u₀:=DFunLike.congr_fun H u
    have v₀:=DFunLike.congr_fun H v
    exact u₀.trans ((congrArg (mfderiv (𝓡 2) Iₙ F.symm (F y)) U).trans v₀.symm)
  have GJ:Injective (mfderiv Iₙ IG j y):=by
    change Injective (mfderiv Iₙ IG ((Subtype.val:ActualEndUnitSphere→SpaceModel)∘F) y)
    rw [mfderiv_comp y (cs.contMDiffAt.mdifferentiableAt (by simp)) (fs.contMDiffAt.mdifferentiableAt (by simp))]
    exact (mfderiv_coe_sphere_injective (F y)).comp Fj
  have columns:∀u:Ω,L z u=(mfderiv Iₙ IG j y) ((mfderiv I₂ Iₙ e.symm z) u):=by
    intro u
    have E:=mfderiv_comp_apply (I:=I₂) (I':=Iₙ) (I'':=IG) z
      (js.contMDiffAt.mdifferentiableAt (by simp)) ds u
    rw [mfderiv_eq_fderiv] at E
    exact E
  have nz:‖n z‖=1:=by
    have h:dist (n z) 0=1:=(F y).property
    rwa [dist_zero_right] at h
  have nd:DifferentiableAt ℝ n z:=(ns.contDiffAt (e.open_target.mem_nhds Z)).differentiableAt (by simp)
  have n0:∀ w:Ω,‖n w‖=1:=by
    intro w
    have h:dist (n w) 0=1:=(F (e.symm w)).property
    rwa [dist_zero_right] at h
  have tang(u:Ω):inner ℝ (n z) (L z u)=0:=by
    have h:(fun w=>‖n w‖^2)=(fun _ : Ω=>(1:ℝ)):=funext (fun w=>by rw [n0,one_pow])
    have K:=nd.hasFDerivAt.norm_sq.fderiv
    rw [h, (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).fderiv] at K
    have T:=DFunLike.congr_fun K u
    change 0=(2:ℕ) • inner ℝ (n z) (L z u) at T
    rw [two_nsmul] at T
    linarith only [T]
  let B : Ω→L[ℝ]SpaceModel := (mfderiv Iₙ IG j y).comp (mfderiv I₂ Iₙ e.symm z)
  have readB (u:Ω):B u=L z u:=(columns u).symm
  have injB:Injective B:=GJ.comp Dinv
  refine ⟨?_,?_,tang,?_,?_⟩
  · intro u v
    change inner ℝ (L z u) (L z v)=inner ℝ (L z v) (L z u)
    exact real_inner_comm _ _
  · intro u U
    have a:L z u≠0:=by
      intro empty
      apply U
      exact injB (show B u=B 0 by rw [readB,empty,map_zero])
    change 0 < inner ℝ (L z u) (L z u)
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr a)
  · intro u v
    change inner ℝ (B u) (B v)=inner ℝ (L z u) (L z v)
    exact congrArg₂ (inner ℝ : SpaceModel→SpaceModel→ℝ) (readB u) (readB v)
  · intro r u v g
    have A:(fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,z))=
        r • (L z).comp (ContinuousLinearMap.snd ℝ ℝ Ω)+
        ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ Ω) (n z):=by
      have h₁:HasFDerivAt (Prod.fst:ℝ×Ω→ℝ) (ContinuousLinearMap.fst ℝ ℝ Ω) (r,z):=hasFDerivAt_fst
      have h₂:HasFDerivAt (Prod.snd:ℝ×Ω→Ω) (ContinuousLinearMap.snd ℝ ℝ Ω) (r,z):=hasFDerivAt_snd
      have hn:HasFDerivAt n (L z) z:=nd.hasFDerivAt
      exact (h₁.smul (hn.comp (r,z) h₂)).fderiv
    have legs (u:ℝ×Ω):g u=u.1 • n z+r • L z u.2:=by
      change fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,z) u=_
      rw [A]
      change r • L z u.2+u.1 • n z=_
      exact add_comm _ _
    have same:inner ℝ (n z) (n z)=1:=by rw [real_inner_self_eq_norm_sq,nz,one_pow]
    have o(u:Ω):inner ℝ (L z u) (n z)=0:=(real_inner_comm _ _).trans (tang u)
    rw [legs u,legs v]
    change inner ℝ (u.1 • n z+r • L z u.2) (v.1 • n z+r • L z v.2)
      = u.1*v.1+r^2*inner ℝ (L z u.2) (L z v.2)
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,tang,o,same,mul_zero,mul_one,add_zero,zero_add]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_round_outer_screen_is_smooth_strictly_positive_and_is_the_same_cartesian_radial_split
