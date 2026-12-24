import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_NATIVE_EDGE_SECTION_INTO_ORIGINAL_SPACETIME_IS_SMOOTH_IN_ITS_OWN_CENTERED_ANGULAR_ATLAS_R5
import TOD6_OTHER_END_ACTUAL_LOCAL_SMOOTH_ISOMETRY_OF_THE_TRUE_ANGULAR_METRIC_ON_A_COMPACT_LABEL_SURFACE_PROPAGATES_TO_ALL_REAL_TIMES_AND_JOINT_SMOOTHNESS_WITHOUT_AN_INVARIANT_CUT_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_genuine_original_stationary_generator_label_action_on_the_true_compact_edge_is_jointly_smooth_for_every_real_time_by_its_actual_physical_centered_room
    (H:ClassificationInput (M:=M) (S:=S)){X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X]
    [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X][CompactSpace X](q:X→M)(A:(x:X)→OriginalNormalizedSmoothNullLeafRoom H (q x))
    (e:X→OpenPartialHomeomorph X (ℝ×ℝ))(chart:∀x,chartAt (ℝ×ℝ) x=e x)
    (tgt:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e i).symm) y)
    (P:ℝ→X→X)(zero:∀x,P 0 x=x)(law:∀s t x,P (s+t) x=P s (P t x))
    (loc:∀i,∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i),P w.1 w.2∈(e i).source ∧ e i (P w.1 w.2)=((A i).read (H.flow.eval w.1 (q w.2))).2.1):
    let I:=𝓘(ℝ,ℝ×ℝ)
    ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×X=>P w.1 w.2) ∧ (∀s,ContMDiff I I ∞ (P s)) ∧ ContMDiff I STModel ∞ q:=by
  intro I
  let J:=RModel.prod I
  let B:=fun w:ℝ×X=>H.flow.eval w.1 (q w.2)
  let L:=fun v:OriginalGeneratorTubeParameters=>v.2.1
  have qs:ContMDiff I STModel ∞ q:=the_actual_embedding_of_the_selected_ordinary_edge_into_its_original_spacetime_is_smooth_in_the_same_native_centered_atlas q e chart tgt
  have bs:ContMDiff J STModel ∞ B:=H.flow_smooth.comp (contMDiff_fst.prodMk (qs.comp contMDiff_snd))
  have ls:ContMDiff 𝓘(ℝ,OriginalGeneratorTubeParameters) 𝓘(ℝ,ℝ×ℝ) ∞ L:=contMDiff_iff_contDiff.mpr (contDiff_snd.fst)
  let γ: (x:X)→TangentSpace I x→L[ℝ]TangentSpace I x→L[ℝ]ℝ:=fun _=>0
  have germ(i:X):∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i),ContMDiffAt J I ∞ (fun z:ℝ×X=>P z.1 z.2) w:=by
    let E:=e i
    let f:=L∘(A i).read∘B
    have b0:B (0,i)=q i:=H.flow.zero _
    have bt:Tendsto B (𝓝 (0,i)) (𝓝 (q i)):=b0 ▸ (bs.continuous.tendsto (0,i))
    have inv:ContMDiffOn I I ∞ E.symm E.target:=by
      change ContMDiffOn _ _ _ (e i).symm (e i).target
      rw [←chart i]
      exact contMDiffOn_chart_symm (I:=I) (x:=i)
    have ee:∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i), P w.1 w.2=E.symm (f w) ∧ f w∈E.target:=(loc i).mono (fun w h=>by
      have same:E (P w.1 w.2)=f w:=h.2
      exact ⟨same ▸ (E.left_inv h.1).symm,same ▸ E.map_source h.1⟩)
    filter_upwards [bt.eventually (A i).smooth_read,ee,eventually_eventually_nhds.mpr (ee.mono (fun _ h=>h.1))] with w rd inE eqn
    have fs:ContMDiffAt J I ∞ f w:=ls.contMDiffAt.comp w (rd.comp w bs.contMDiffAt)
    exact ((inv.contMDiffAt (E.open_target.mem_nhds inE.2)).comp w fs).congr_of_eventuallyEq eqn
  obtain ⟨joint,whole⟩:=an_all_time_generator_label_action_with_the_true_local_smooth_isometric_germ_on_each_point_of_one_compact_surface_is_jointly_smooth_and_preserves_the_same_angular_metric_at_every_real_time γ P zero law (fun i=>(germ i).mono (fun _ h=>⟨h,fun _ _=>rfl⟩))
  exact ⟨joint,fun s=>(whole s).1,qs⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_genuine_original_stationary_generator_label_action_on_the_true_compact_edge_is_jointly_smooth_for_every_real_time_by_its_actual_physical_centered_room
