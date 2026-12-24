import C30RSeatEndsStationaryMaterialGaussianRoom
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- One common open neighborhood for all differentiability orders: use the
genuinely smooth chart IVP and its open domain, not a shrinking family of
neighborhoods obtained from smoothness just at the zero launch. -/
theorem the_same_true_smooth_physical_exponential_of_the_material_screen_is_smooth_on_one_open_joint_signed_radial_and_label_room
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(b:E→M)(N:(x:E)→TVec (b x))(x:E)(p:M):
    let e:=extChartAt STModel p;let j:=fun z:ℝ×E=>H.actualExpBase (b z.2,z.1 • N z.2)
    b x∈e.source→
    (∀ᶠ z in 𝓝 x,ContMDiffAt 𝓘(ℝ,E) STModel ∞ b z ∧ ContDiffAt ℝ ∞ (fun u=>chartForward p (b u) (N u)) z)→
    ∃U:Set (ℝ×E),IsOpen U ∧ ((0:ℝ),x)∈U ∧ (∀z∈U,b z.2∈e.source ∧ j z∈e.source) ∧
       ContDiffOn ℝ ∞ (e∘j) U ∧ ∀z∈U,ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ j z:=by
  intro e j bx reg
  let Λ:=fun z:ℝ×E=>phaseIn p (b z.2,z.1 • N z.2)
  obtain ⟨B,smooth⟩:=actualChartIVP_exists_smooth H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) (e (b x)) (e.map_source bx)
  have admit:Λ (0,x)∈B.domain:=by
    change (e (b x),chartForward p (b x) ((0:ℝ) • N x))∈B.domain
    rw [zero_smul,map_zero];exact B.domain_mem
  have near:∀ᶠ y in 𝓝 x,b y∈e.source:=reg.self_of_nhds.1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds bx)
  obtain ⟨O,keep,oo,ox⟩:=mem_nhds_iff.mp (reg.and near)
  have Bsrc(z:ℝ×E)(hz:z.2∈O):ContDiffAt ℝ ∞ (fun w:ℝ×E=>e (b w.2)) z:=by
    have a:= (keep hz).1.1
    have bsrc:= (keep hz).2
    have esm:ContMDiffAt STModel STModel ∞ e (b z.2):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using bsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (esm.comp z.2 a)).comp z contDiffAt_snd
  have Vsrc(z:ℝ×E)(hz:z.2∈O):ContDiffAt ℝ ∞ (fun w:ℝ×E=>chartForward p (b w.2) (w.1 • N w.2)) z:=by
    apply (contDiffAt_fst.smul (((keep hz).1.2).comp z contDiffAt_snd)).congr_of_eventuallyEq
    exact Eventually.of_forall (fun w:ℝ×E=>(chartForward p (b w.2)).map_smul w.1 (N w.2))
  have L(z:ℝ×E)(hz:z.2∈O):ContDiffAt ℝ ∞ Λ z:=(Bsrc z hz).prodMk (Vsrc z hz)
  let U:=((Prod.snd:ℝ×E→E) ⁻¹' O)∩Λ ⁻¹' B.domain
  have lc:ContinuousOn Λ ((Prod.snd:ℝ×E→E) ⁻¹' O):=fun z hz=>(L z hz).continuousAt.continuousWithinAt
  have good:IsOpen U:=lc.isOpen_inter_preimage (oo.preimage continuous_snd) B.domain_open
  have read(z:ℝ×E)(hz:z∈U):∀ᶠ w in 𝓝 z,j w∈e.source ∧ e (j w)=B.exp (Λ w):=
    H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase (fun w:ℝ×E=>b w.2) (fun w=>w.1 • N w.2) z p (keep hz.1).2 ((keep hz.1).1.1.continuousAt.comp continuousAt_snd) (Vsrc z hz.1).continuousAt B hz.2
  have jet(z:ℝ×E)(hz:z∈U):ContDiffAt ℝ ∞ (e∘j) z:=
    ((B.actual_exp_contDiffAt_infty smooth hz.2).comp z (L z hz.1)).congr_of_eventuallyEq ((read z hz).mono (fun _ h=>h.2))
  refine ⟨U,good,⟨ox,admit⟩,fun z hz=>⟨(keep hz.1).2,(read z hz).self_of_nhds.1⟩,fun z hz=>(jet z hz).contDiffWithinAt,?_⟩
  intro z hz
  have src:= (read z hz).self_of_nhds.1
  have v:ContMDiffAt STModel STModel ∞ e.symm (e (j z)):=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source src))
  have bjet:ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (e∘j) z:=contMDiffAt_iff_contDiffAt.mpr (jet z hz)
  apply (v.comp z bjet).congr_of_eventuallyEq
  exact (read z hz).mono (fun w h=>(e.left_inv h.1).symm)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_smooth_physical_exponential_of_the_material_screen_is_smooth_on_one_open_joint_signed_radial_and_label_room
