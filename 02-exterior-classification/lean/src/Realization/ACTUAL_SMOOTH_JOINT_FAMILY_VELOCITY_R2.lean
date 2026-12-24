import DOC_ACTUAL_FLOWBOX_SMOOTH_FORWARD
import DOC_SWEEP_PHYSICAL_SLOTS_R2

/-! A jointly smooth family with the actual identity at time zero has
a continuous physical velocity, read on every original manifold chart.
No group law is needed for the time-direction field. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

theorem actual_smooth_joint_family_slice_and_continuous_native_velocity
    (f:ℝ×M→M) (F:ContMDiff (RModel.prod STModel) STModel ∞ f)
    (zero:∀ x,f (0,x)=x) :
    (∀ x,ContMDiff RModel STModel ∞ (fun t=>f (t,x))) ∧
    ContinuousDirection (fun x=>velocity (fun t=>f (t,x)) 0) := by
  have sl (x:M) : ContMDiff RModel STModel ∞ (fun t=>f (t,x)) := by
    exact F.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨sl,?_⟩
  intro p
  let e:=extChartAt STModel p
  let Ψ:=fun a:ℝ×SpaceTimeModel=>f (a.1,e.symm a.2)
  let U:=(univ:Set ℝ) ×ˢ e.target
  let W:=U∩Ψ ⁻¹' e.source
  have hU:IsOpen U:=isOpen_univ.prod (isOpen_extChartAt_target p)
  have hΨ:ContinuousOn Ψ U :=
    F.continuous.continuousOn.comp
      (continuous_fst.continuousOn.prodMk
        ((continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ ha=>ha.2)))
      (fun _ _=>mem_univ _)
  have hW:IsOpen W:=hΨ.isOpen_inter_preimage hU (isOpen_extChartAt_source p)
  let G:=fun a:ℝ×SpaceTimeModel=>e (Ψ a)
  let J:=modelWithCornersSelf ℝ (ℝ×SpaceTimeModel)
  have hf:ContMDiffOn J RModel ∞ (Prod.fst:ℝ×SpaceTimeModel→ℝ) W :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
  have hs:ContMDiffOn J STModel ∞ (Prod.snd:ℝ×SpaceTimeModel→SpaceTimeModel) W :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
  have hei:ContMDiffOn STModel STModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm p
  have hcoord:ContMDiffOn J (RModel.prod STModel) ∞
      (fun a:ℝ×SpaceTimeModel=>(a.1,e.symm a.2)) W :=
    hf.prodMk (hei.comp hs (fun _ a=>a.1.2))
  have FP:ContMDiffOn (RModel.prod STModel) STModel ∞ f univ:=F.contMDiffOn
  have hadd:ContMDiffOn J STModel ∞ Ψ W:=FP.comp hcoord (fun _ _=>mem_univ _)
  have T:ContMDiffOn STModel STModel ∞ e (chartAt SpaceTimeModel p).source := contMDiffOn_extChartAt
  have GG:ContDiffOn ℝ ∞ G W := contMDiffOn_iff_contDiffOn.mp
    (T.comp hadd (show MapsTo Ψ W (chartAt SpaceTimeModel p).source from fun x hx=>by
      have H : Ψ x∈e.source:=hx.2
      simpa only [e,extChartAt_source] using H))
  have G₁:ContDiffOn ℝ 1 G W := GG.of_le (by simp)
  have hz:MapsTo (fun z:SpaceTimeModel=>((0:ℝ),z)) e.target W := by
    intro z h
    refine ⟨⟨mem_univ _,h⟩,?_⟩
    change f (0,e.symm z)∈e.source
    rw [zero]
    exact e.map_target h
  have hpath:Continuous (fun z:SpaceTimeModel=>((0:ℝ),z)) := continuous_const.prodMk continuous_id
  refine ((jointChartDifferential_eval_continuousOn G hW G₁ (1,0)).comp hpath.continuousOn hz).congr ?_
  intro z hZ
  have gg := ((G₁ (0,z) (hz hZ)).contDiffAt (hW.mem_nhds (hz hZ))).differentiableAt (by decide)
  let c:=fun t:ℝ=>f (t,e.symm z)
  have hc:c 0=e.symm z:=zero _
  have he:c 0∈e.source:=hc.symm ▸ e.map_target hZ
  have read:=actualChartVelocity_eq_fderiv p c 0 ((sl (e.symm z)).contMDiffAt.mdifferentiableAt (by simp)) he
  dsimp only at read
  rw [hc] at read
  exact read.trans (jointChartTimeDifferential_eq_slice G 0 1 z gg)

end
end EMClassification
#print axioms EMClassification.actual_smooth_joint_family_slice_and_continuous_native_velocity
