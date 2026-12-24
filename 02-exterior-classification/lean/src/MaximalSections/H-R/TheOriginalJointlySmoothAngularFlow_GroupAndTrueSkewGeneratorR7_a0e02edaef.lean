import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

local notation "A2" => ℝ×ℝ
local notation "Ia" => 𝓘(ℝ,A2)
local notation "It" => 𝓘(ℝ,ℝ)
local notation "EndA" => A2→L[ℝ]A2

private theorem originalIsometryJetGeneratorReadsSkew
    (G : A2→L[ℝ]A2→L[ℝ]ℝ) (J : ℝ→EndA) (A : EndA)
    (one : J 0=ContinuousLinearMap.id ℝ A2) (D : HasDerivAt J A 0)
    (fix : ∀ t u v,G (J t u) (J t v)=G u v) (u v : A2) :
    G (A u) v + G u (A v)=0 := by
  have uD : HasDerivAt (fun t=>J t u) (A u) 0 := by
    simpa only [map_zero,add_zero] using D.clm_apply (hasDerivAt_const (0:ℝ) u)
  have vD : HasDerivAt (fun t=>J t v) (A v) 0 := by
    simpa only [map_zero,add_zero] using D.clm_apply (hasDerivAt_const (0:ℝ) v)
  have bD : HasDerivAt (fun t=>G (J t u)) (G (A u)) 0 :=
    G.hasFDerivAt.comp_hasDerivAt 0 uD
  have E := bD.clm_apply vD
  have T : HasDerivAt (fun t=>G (J t u) (J t v)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (G u v)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall (fun t=>fix t u v)
  have B := E.unique T
  simpa only [one,ContinuousLinearMap.id_apply] using B

variable {C : Type*} [TopologicalSpace C] [ChartedSpace A2 C] [IsManifold Ia ∞ C] [T2Space C]

/-- Joint smoothness of the original angular flow pays the time derivative of
its *physical* first jet on the original fixed mark. The group law and form
preservation likewise survive on that very tangent space. We take both
derivatives in its own extended chart and identify the two readings, rather
than assuming that a continuous tangent representation has a smooth lift. -/
theorem c30rTod5_the_same_genuine_smooth_angular_action_has_its_own_fixed_pole_linear_group_and_skew_time_derivative
    (P : ℝ→C→C) (p : C)
    (pG : ∀ s t x,P (s+t) x=P s (P t x)) (p0 : ∀ x,P 0 x=x)
    (pS : ContMDiff (ModelWithCorners.prod It Ia) Ia ∞ (fun z : ℝ×C=>P z.1 z.2))
    (pf : ∀ t,P t p=p) (γ : A2→L[ℝ]A2→L[ℝ]ℝ)
    (pI : ∀ t u v,γ (mfderiv Ia Ia (P t) p u) (mfderiv Ia Ia (P t) p v)=γ u v) :
    let J : ℝ→EndA := fun t=>mfderiv Ia Ia (P t) p
    let A : EndA := deriv J (0:ℝ)
    HasDerivAt J A 0 ∧ J 0=ContinuousLinearMap.id ℝ A2 ∧
      (∀ s t,J (s+t)=J s * J t) ∧
      ∀ u v,γ (A u) v+γ u (A v)=0 := by
  intro J A
  let c := extChartAt Ia p
  let z := c p
  have Pp : p∈c.source := by simp [c,extChartAt_source]
  have cZ : z∈c.target := c.map_source Pp
  have ci : c.symm z=p := c.left_inv Pp
  have cO : IsOpen c.target := by
    have K : c.target=(chartAt A2 p).target := by simp [c,extChartAt_target]
    rw [K]
    exact (chartAt A2 p).open_target
  have cS : ContMDiffAt Ia Ia ∞ c p := contMDiffAt_extChartAt
  have ciS : ContMDiffAt Ia Ia ∞ c.symm z :=
    ((contMDiffOn_extChartAt_symm (I:=Ia) (n:=∞) p) z cZ).contMDiffAt (cO.mem_nhds cZ)
  have ciD : mfderiv Ia Ia c.symm z=ContinuousLinearMap.id ℝ A2 := by
    have f : c ∘ c.symm =ᶠ[𝓝 z] (id : A2→A2) :=
      (cO.eventually_mem cZ).mono (fun y Y=>c.right_inv Y)
    have t := mfderiv_comp z (ci.symm ▸ cS.mdifferentiableAt (by simp))
      (ciS.mdifferentiableAt (by simp))
    have er := f.mfderiv_eq (I:=Ia) (I':=Ia)
    rw [er,mfderiv_id,ci,show mfderiv Ia Ia c p=ContinuousLinearMap.id ℝ A2
      from mfderiv_extChartAt_self] at t
    change (ContinuousLinearMap.id ℝ A2 : EndA)=
      (ContinuousLinearMap.id ℝ A2).comp (mfderiv Ia Ia c.symm z : EndA) at t
    apply ContinuousLinearMap.ext
    intro v
    have a := congrArg (fun L : EndA=>L v) t
    change v=(mfderiv Ia Ia c.symm z : EndA) v at a
    exact a.symm
  have S₀ (t : ℝ) : ContMDiff Ia Ia ∞ (P t) :=
    pS.comp (contMDiff_const.prodMk contMDiff_id)
  let W (t : ℝ) (x : A2) := c (P t (c.symm x))
  let input : ℝ×A2→ℝ×C := fun x=>(x.1,c.symm x.2)
  have fstS : ContMDiffAt (ModelWithCorners.prod It Ia) It ∞
      (Prod.fst : ℝ×A2→ℝ) (0,z) := contMDiffAt_fst
  have sndS : ContMDiffAt (ModelWithCorners.prod It Ia) Ia ∞
      (Prod.snd : ℝ×A2→A2) (0,z) := contMDiffAt_snd
  have leg : ContMDiffAt (ModelWithCorners.prod It Ia) Ia ∞
      (c.symm ∘ (Prod.snd : ℝ×A2→A2)) (0,z) := ciS.comp (0,z) sndS
  have inS : ContMDiffAt (ModelWithCorners.prod It Ia) (ModelWithCorners.prod It Ia) ∞ input (0,z) :=
    fstS.prodMk leg
  have V : ContMDiffAt (ModelWithCorners.prod It Ia) Ia ∞ (fun x : ℝ×A2=>P x.1 (c.symm x.2)) (0,z) :=
    pS.contMDiffAt.comp _ inS
  have f0 : P 0 (c.symm z)=p := by rw [ci,pf]
  have outer : ContMDiffAt Ia Ia ∞ c (P (0:ℝ) (c.symm z)) := by rw [f0]; exact cS
  have Wm : ContMDiffAt (ModelWithCorners.prod It Ia) Ia ∞ (Function.uncurry W) (0,z) :=
    outer.comp (0,z) V
  have Ws : ContDiffAt ℝ ∞ (Function.uncurry W) (0,z) := by
    rw [← contMDiffAt_iff_contDiffAt,modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact Wm
  have Jw (t : ℝ) : fderiv ℝ (W t) z=J t := by
    rw [←mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro x
    have hv := mfderiv_comp z (I:=Ia) (I':=Ia) (I'':=Ia)
      (f:=c.symm) (g:=P t) ((S₀ t).mdifferentiableAt (by simp))
      (ciS.mdifferentiableAt (by simp))
    rw [ci,ciD] at hv
    have hv' := congrArg (fun L : EndA=>L x) hv
    change (mfderiv Ia Ia (P t∘c.symm) z : EndA) x=J t x at hv'
    have hM : MDifferentiableAt Ia Ia (P t ∘ c.symm) z :=
      ((S₀ t).mdifferentiableAt (by simp)).comp z (ciS.mdifferentiableAt (by simp))
    have xf : (P t∘c.symm) z=p := by change P t (c.symm z)=p; rw [ci,pf]
    have csAt : MDifferentiableAt Ia Ia c ((P t∘c.symm) z) := by
      rw [xf]
      exact cS.mdifferentiableAt (by simp)
    have h := mfderiv_comp z csAt hM
    rw [xf,show mfderiv Ia Ia c p=ContinuousLinearMap.id ℝ A2 from mfderiv_extChartAt_self] at h
    have b := congrArg (fun L : EndA=>L x) h
    change (mfderiv Ia Ia (W t) z : EndA) x =
      (mfderiv Ia Ia (P t∘c.symm) z : EndA) x at b
    exact b.trans hv'
  have JD : HasDerivAt J A 0 := by
    have HC : ContDiffAt ℝ 1 (fun t=>fderiv ℝ (W t) z) 0 :=
      Ws.fderiv contDiffAt_const (by simp)
    have H : DifferentiableAt ℝ J 0 := by
      rw [←funext Jw]
      exact HC.differentiableAt (by norm_num)
    exact H.hasDerivAt
  have J0 : J 0=ContinuousLinearMap.id ℝ A2 := by
    change mfderiv Ia Ia (P 0) p=_
    rw [show P 0=id from funext p0,mfderiv_id] <;> rfl
  have JG (s t : ℝ) : J (s+t)=J s*J t := by
    change mfderiv Ia Ia (P (s+t)) p=_
    rw [show P (s+t)=P s∘P t from funext (pG s t),
      mfderiv_comp p ((S₀ s).mdifferentiableAt (by simp))
        ((S₀ t).mdifferentiableAt (by simp)),pf t]
    rfl
  exact ⟨JD,J0,JG,originalIsometryJetGeneratorReadsSkew γ J A J0 JD pI⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_smooth_angular_action_has_its_own_fixed_pole_linear_group_and_skew_time_derivative
