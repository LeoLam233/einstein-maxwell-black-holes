import C30RTod5ThePhysicalAngularGeneratorOfTheActualStationaryMotionIsSmoothInEveryOneOfItsSameTerminalChartsR4

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

/-- The angular differential used in the true stationary writer is the
cap's exact physical generator, computed through the same receiving
chart at the same label. The angular identity is retained as a germ. -/
theorem c30rTod5_the_actual_cap_angles_differentiate_the_true_stationary_action_with_exactly_the_original_time_column
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (P:ℝ→C→C)(zero:∀x,P 0 x=x)
    (ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×C=>P w.1 w.2))
    (e:OpenPartialHomeomorph C Ω)
    (es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (a:Ω)(atgt:a∈e.target):
    let F(w:ℝ×Ω):Ω:=e (P w.1 (e.symm w.2))
    let y:=e.symm a
    let Y:=mfderiv I₂ I₂ e y (mfderiv RModel I₂ (fun t:ℝ=>P t y) 0 (1:ℝ))
    HasFDerivAt F (fderiv ℝ F (0,a)) (0,a) ∧ fderiv ℝ F (0,a) (1,0)=Y ∧
      (∀ᶠ z in 𝓝 a,F (0,z)=z) :=by
  intro F y Y
  let B:Set (ℝ×Ω):=univ×ˢe.target
  let p(w:ℝ×Ω):C:=P w.1 (e.symm w.2)
  let U:=B∩p ⁻¹' e.source
  have bo:IsOpen B:=isOpen_univ.prod e.open_target
  have emp:MapsTo (fun w:ℝ×Ω=>w.2) B e.target:=fun _ W=>W.2
  have js:ContMDiffOn (RModel.prod I₂) (RModel.prod I₂) ∞
      (fun w:ℝ×Ω=>(w.1,e.symm w.2)) B:=
    contMDiff_fst.contMDiffOn.prodMk (ei.comp contMDiff_snd.contMDiffOn emp)
  have pS:ContMDiffOn (RModel.prod I₂) I₂ ∞ p B:=ps.comp_contMDiffOn js
  have uo:IsOpen U:=pS.continuousOn.isOpen_inter_preimage bo e.open_source
  have native:ContMDiffOn (RModel.prod I₂) I₂ ∞ F U:=
    es.comp (pS.mono (show U⊆B from inter_subset_left)) (fun _ W=>W.2)
  have fs:ContDiffOn ℝ ∞ F U:=by
    apply contMDiffOn_iff_contDiffOn.mp
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at native
    exact native
  have Z:(0,a)∈U:=by
    refine ⟨⟨mem_univ _,atgt⟩,?_⟩
    change P 0 (e.symm a)∈e.source
    rw [zero]
    exact e.map_target atgt
  have fd:=((fs.contDiffAt (uo.mem_nhds Z)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fd,?_,(e.open_target.eventually_mem atgt).mono (fun z hz=>by
    change e (P 0 (e.symm z))=z
    rw [zero,e.right_inv hz])⟩
  let l:ℝ→ℝ×Ω:=fun s=>(s,a)
  have lD:HasDerivAt l ((1:ℝ),(0:Ω)) 0:=(hasDerivAt_id 0).prodMk (hasDerivAt_const 0 a)
  have d:=fd.comp_hasDerivAt 0 lD
  have gp:MDifferentiableAt RModel I₂ (fun s=>P s y) 0:=
    (ps.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp)
  have ge:MDifferentiableAt I₂ I₂ e (P 0 y):=by
    rw [zero]
    exact (es.contMDiffAt (e.open_source.mem_nhds (e.map_target atgt))).mdifferentiableAt (by simp)
  have cha:=mfderiv_comp_apply 0 ge gp (1:ℝ)
  rw [zero,mfderiv_eq_fderiv] at cha
  have d₀:fderiv ℝ (F∘l) 0 (1:ℝ)=fderiv ℝ F (0,a) ((1:ℝ),(0:Ω)):=by
    simpa using DFunLike.congr_fun d.hasFDerivAt.fderiv (1:ℝ)
  exact d₀.symm.trans cha
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_cap_angles_differentiate_the_true_stationary_action_with_exactly_the_original_time_column
