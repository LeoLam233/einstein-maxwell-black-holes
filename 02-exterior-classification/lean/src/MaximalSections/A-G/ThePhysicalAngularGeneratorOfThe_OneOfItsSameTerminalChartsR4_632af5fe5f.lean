import C30RTod5TheOriginalHeterogeneousMaterialAngularFieldsGiveTheSameIntrinsicPhysicalCapModelInEveryExactTerminalRoomR2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Y V E:Type*}[TopologicalSpace Y][NormedAddCommGroup V][NormedSpace ℝ V][ChartedSpace V Y]
 [NormedAddCommGroup E][NormedSpace ℝ E]
local notation "IV" => 𝓘(ℝ,V)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The cap's angular velocity in the fixed stationary time is the
literal generator of the end's jointly smooth physical angular action.
Write it by differentiating the same local time-angle map, so its
smoothness does not require a different angular field on the cap. -/
theorem c30rTod5_the_original_stationary_angular_generator_has_a_smooth_written_value_in_each_actual_cap_chart
    (P:ℝ→Y→Y)(zero:∀y,P 0 y=y)
    (ps:ContMDiff (ModelWithCorners.prod IR IV) IV ∞ (fun z:ℝ×Y=>P z.1 z.2))
    (e:OpenPartialHomeomorph Y E)
    (es:ContMDiffOn IV IE ∞ e e.source)
    (ei:ContMDiffOn IE IV ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun z:E=>
      mfderiv IV IE e (e.symm z) (mfderiv IR IV (fun s=>P s (e.symm z)) 0 (1:ℝ))) e.target :=by
  let B:Set (ℝ×E):=univ×ˢe.target
  let p:ℝ×E→Y:=fun w=>P w.1 (e.symm w.2)
  let U:Set (ℝ×E):=B∩p ⁻¹' e.source
  let F:ℝ×E→E:=e∘p
  have bo:IsOpen B:=isOpen_univ.prod e.open_target
  have emp:MapsTo (fun w:ℝ×E=>w.2) B e.target:=fun _ W=>W.2
  have js:ContMDiffOn (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IV) ∞
      (fun w:ℝ×E=>(w.1,e.symm w.2)) B :=
    contMDiff_fst.contMDiffOn.prodMk (ei.comp contMDiff_snd.contMDiffOn emp)
  have pS:ContMDiffOn (ModelWithCorners.prod IR IE) IV ∞ p B:=ps.comp_contMDiffOn js
  have uo:IsOpen U:=pS.continuousOn.isOpen_inter_preimage bo e.open_source
  have native:ContMDiffOn (ModelWithCorners.prod IR IE) IE ∞ F U:=
    es.comp (pS.mono (show U⊆B from inter_subset_left)) (fun _ W=>W.2)
  have fs:ContDiffOn ℝ ∞ F U:=by
    apply contMDiffOn_iff_contDiffOn.mp
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at native
    exact native
  have fd:ContDiffOn ℝ ∞ (fderiv ℝ F) U:=fs.fderiv_of_isOpen uo (m:=∞) (by simp)
  let u:E→ℝ×E:=fun z=>(0,z)
  have uc:ContDiff ℝ ∞ u:=contDiff_const.prodMk contDiff_id
  have mu:MapsTo u e.target U:=by
    intro z Z
    refine ⟨⟨mem_univ _,Z⟩,?_⟩
    change P 0 (e.symm z)∈e.source
    rw [zero]
    exact e.map_target Z
  have sm:ContDiffOn ℝ ∞ (fun z=>fderiv ℝ F (u z) ((1:ℝ),(0:E))) e.target:=
    (fd.comp uc.contDiffOn mu).clm_apply contDiffOn_const
  refine sm.congr ?_
  intro z Z
  let y:=e.symm z
  let l:ℝ→ℝ×E:=fun s=>(s,z)
  have lD:HasDerivAt l ((1:ℝ),(0:E)) 0:=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 z)
  have fD:HasFDerivAt F (fderiv ℝ F (u z)) (u z):=
    ((fs.contDiffAt (uo.mem_nhds (mu Z))).differentiableAt (by simp)).hasFDerivAt
  have d:=fD.comp_hasDerivAt 0 lD
  have gp:MDifferentiableAt IR IV (fun s=>P s y) 0 :=
    (ps.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp)
  have ge:MDifferentiableAt IV IE e (P 0 y) := by
    rw [zero]
    exact (es.contMDiffAt (e.open_source.mem_nhds (e.map_target Z))).mdifferentiableAt (by simp)
  have cha:=mfderiv_comp_apply 0 ge gp (1:ℝ)
  rw [zero] at cha
  rw [mfderiv_eq_fderiv] at cha
  have d₀:fderiv ℝ (F∘l) 0 (1:ℝ)=fderiv ℝ F (u z) ((1:ℝ),(0:E)):=by
    simpa using DFunLike.congr_fun d.hasFDerivAt.fderiv (1:ℝ)
  exact cha.symm.trans d₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_stationary_angular_generator_has_a_smooth_written_value_in_each_actual_cap_chart
