import TOD6_OTHER_END_ACTUAL_C30R_TWO_TRUE_ORDINARY_SHEET_MAPS_WITH_MATCHING_ANGLE_GERMS_HAVE_THE_SAME_ORIGINAL_METRIC_PULLBACK_WHILE_THEIR_NATIVE_CLOCKS_MAY_DIFFER_R2
import TOD6_OTHER_END_ACTUAL_C30R_ALL_REAL_STATIONARY_LABEL_TRANSLATIONS_ON_THE_ORIGINAL_COMPACT_ORDINARY_EDGE_ARE_JOINTLY_SMOOTH_IN_THE_PHYSICAL_CENTERED_ATLAS_R5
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

namespace ClassificationInput
noncomputable def actualOrdinarySectionForm
    (H:ClassificationInput (M:=M) (S:=S)){X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X]
    (q:X→M)(x:X):TangentSpace 𝓘(ℝ,ℝ×ℝ) x→L[ℝ]TangentSpace 𝓘(ℝ,ℝ×ℝ) x→L[ℝ]ℝ:=
  let D : (ℝ×ℝ) →L[ℝ] SpaceTimeModel := mfderiv 𝓘(ℝ,ℝ×ℝ) STModel q x
  let b : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ := H.g (q x)
  let left : (ℝ×ℝ) →L[ℝ] SpaceTimeModel →L[ℝ] ℝ := b.comp D
  let right : SpaceTimeModel →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ := left.flip
  let both : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ := (right.comp D).flip
  both

theorem the_real_stationary_action_on_the_actual_selected_ordinary_finite_edge_preserves_the_same_physical_pullback_metric_of_its_true_section_at_every_real_time
    (H:ClassificationInput (M:=M) (S:=S)){X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X]
    [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X][CompactSpace X](q:X→M)(ord:∀x,q x∈H.Hplus)
    (A:(x:X)→OriginalNormalizedSmoothNullLeafRoom H (q x))(e:X→OpenPartialHomeomorph X (ℝ×ℝ))
    (chart:∀i,chartAt (ℝ×ℝ) i=e i)(read:∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x)
    (tgt:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e i).symm) y)
    (P:ℝ→X→X)(zero:∀x,P 0 x=x)(law:∀s t x,P (s+t) x=P s (P t x))
    (loc:∀i,∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i),P w.1 w.2∈(e i).source ∧ e i (P w.1 w.2)=((A i).read (H.flow.eval w.1 (q w.2))).2.1):
    let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
    ContMDiff I STModel ∞ q ∧ ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×X=>P w.1 w.2) ∧
      ∀s,ContMDiff I I ∞ (P s) ∧ ∀x,∀u v:TangentSpace I x,γ (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x v)=γ x u v:=by
  intro I γ
  let J:=RModel.prod I;let F:=fun w:ℝ×X=>P w.1 w.2
  let B:=fun w:ℝ×X=>H.flow.eval w.1 (q w.2)
  obtain ⟨joint,each,qs⟩:=H.the_genuine_original_stationary_generator_label_action_on_the_true_compact_edge_is_jointly_smooth_for_every_real_time_by_its_actual_physical_centered_room q A e chart tgt P zero law loc
  have bs:ContMDiff J STModel ∞ B:=H.flow_smooth.comp (contMDiff_fst.prodMk (qs.comp contMDiff_snd))
  have cnt:Continuous (q∘F):=qs.continuous.comp joint.continuous
  have closed(x:X):q x∈H.HplusClosed:=(ord x).1
  have localIso(i:X):∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i),ContMDiffAt J I ∞ F w ∧
      ∀u v:TangentSpace I w.2,γ (F w) (mfderiv I I (P w.1) w.2 u) (mfderiv I I (P w.1) w.2 v)=γ w.2 u v:=by
    obtain ⟨O,op,oi,compare⟩:=(A i).two_actual_maps_into_the_same_true_ordinary_horizon_with_the_same_angular_germ_have_identical_physical_pullback_forms_even_when_their_original_spacetime_events_differ (X:=X) (ord i)
    let R:=fun m:M=>((A i).read m).2.1
    have bz:B (0,i)=q i:=H.flow.zero _
    have qz:(q∘F) (0,i)=q i:=congrArg q (zero i)
    have bO:∀ᶠ w in 𝓝 ((0:ℝ),i),B w∈O:=(bz ▸ bs.continuous.tendsto (0,i)).eventually (op.mem_nhds oi)
    have qO:∀ᶠ w in 𝓝 ((0:ℝ),i),q (F w)∈O:=(qz ▸ cnt.tendsto (0,i)).eventually (op.mem_nhds oi)
    have angular:∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),i),R (q (F w))=R (B w):=(loc i).mono (fun w h=>(read i (F w) h.1).trans h.2)
    filter_upwards [bO,qO,eventually_eventually_nhds.mpr angular] with w ob oq near
    refine ⟨joint.contMDiffAt,?_⟩
    let f:=q∘P w.1
    let g:=H.flow.eval w.1∘q
    have ps:MDifferentiableAt I I (P w.1) w.2:=(each w.1).contMDiffAt.mdifferentiableAt (by simp)
    have fs:MDifferentiableAt I STModel f w.2:=(qs.comp (each w.1)).contMDiffAt.mdifferentiableAt (by simp)
    have gs:MDifferentiableAt I STModel g w.2:=((H.metric_stationary w.1).1.comp qs).contMDiffAt.mdifferentiableAt (by simp)
    have ang:(R∘f)=ᶠ[𝓝 w.2](R∘g):=(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually near
    have sides:∀ᶠ y in 𝓝 w.2,f y∈H.HplusClosed ∧ g y∈H.HplusClosed:=Filter.Eventually.of_forall (fun y=>⟨closed _,H.actual_Hplus_closed_stationary w.1 (closed y)⟩)
    intro u v
    have price:=compare f g w.2 oq ob fs gs sides ang u v
    have ds:MDifferentiableAt STModel STModel (H.flow.eval w.1) (q w.2):=(H.metric_stationary w.1).1.contMDiffAt.mdifferentiableAt (by simp)
    have q₁:MDifferentiableAt I STModel q (P w.1 w.2):=qs.contMDiffAt.mdifferentiableAt (by simp)
    have q₂:MDifferentiableAt I STModel q w.2:=qs.contMDiffAt.mdifferentiableAt (by simp)
    dsimp only [f,g] at price
    rw [mfderiv_comp w.2 q₁ ps,mfderiv_comp w.2 ds q₂] at price
    exact price.trans ((H.metric_stationary w.1).2 (q w.2) (mfderiv I STModel q w.2 u) (mfderiv I STModel q w.2 v)).symm
  exact ⟨qs,an_all_time_generator_label_action_with_the_true_local_smooth_isometric_germ_on_each_point_of_one_compact_surface_is_jointly_smooth_and_preserves_the_same_angular_metric_at_every_real_time γ P zero law localIso⟩
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_real_stationary_action_on_the_actual_selected_ordinary_finite_edge_preserves_the_same_physical_pullback_metric_of_its_true_section_at_every_real_time
