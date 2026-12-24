import TOD6_OTHER_END_ACTUAL_C30R_THE_METRIC_READ_FROM_THE_ACTUAL_ORDINARY_TIME_AND_ANGLE_SWEEP_IS_THE_POSITIVE_EUCLIDEAN_ANGLE_PAIRING_AT_ITS_CENTER
import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_STATIONARY_ACTION_ON_THE_ORIGINAL_COMPACT_ORDINARY_EDGE_IS_AN_ALL_TIME_ISOMETRY_OF_THE_ACTUAL_SECTION_METRIC_WITHOUT_AN_INVARIANT_SECTION_R5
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

theorem ClassificationInput.the_true_section_form_of_the_centered_ordinary_finite_edge_is_positive_definite_because_its_native_angle_derivative_is_the_invertible_actual_chart_row
    (H:ClassificationInput (M:=M) (S:=S)){X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    (q:X→M)(ord:∀x,q x∈H.Hplus)(A:(x:X)→OriginalNormalizedSmoothNullLeafRoom H (q x))
    (e:X→OpenPartialHomeomorph X (ℝ×ℝ))(chart:∀i,chartAt (ℝ×ℝ) i=e i)
    (read:∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x)
    (qs:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q):
    let I:=𝓘(ℝ,ℝ×ℝ);∀x:X,∀u:TangentSpace I x,u≠0→0<H.actualOrdinarySectionForm q x u u:=by
  intro I x u non
  let E:=e x
  have own:x∈E.source:=by change x∈(e x).source; rw [←chart x]; exact mem_chart_source (ℝ×ℝ) x
  have cu:MDifferentiableAt I I E x:=by
    have z:ContMDiffOn I I ∞ E E.source:=by rw [show E=chartAt (ℝ×ℝ) x from (chart x).symm];exact contMDiffOn_chart (I:=I)
    exact (z.contMDiffAt (E.open_source.mem_nhds own)).mdifferentiableAt (by simp)
  have ci:MDifferentiableAt I I E.symm (E x):=by
    have z:ContMDiffOn I I ∞ E.symm E.target:=by rw [show E=chartAt (ℝ×ℝ) x from (chart x).symm];exact contMDiffOn_chart_symm (I:=I)
    exact (z.contMDiffAt (E.open_target.mem_nhds (E.map_source own))).mdifferentiableAt (by simp)
  have eg:(E.symm∘E)=ᶠ[𝓝 x]id:=by filter_upwards [E.open_source.mem_nhds own] with z hz; exact E.left_inv hz
  have dg:=eg.mfderiv_eq (I:=I) (I':=I)
  rw [mfderiv_comp x ci cu,mfderiv_id] at dg
  let w:ℝ×ℝ:=mfderiv I I E x u
  have wn:w≠0:=by
    intro h
    let D : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) := mfderiv I I E.symm (E x)
    have back:D w=u:=congrArg (fun B:((ℝ×ℝ)→L[ℝ](ℝ×ℝ))=>B u) dg
    exact non (back.symm.trans ((congrArg (fun a:ℝ×ℝ=>D a) h).trans D.map_zero))
  have eqn:(fun y=>((A x).read (q y)).2.1)=ᶠ[𝓝 x]E:=by filter_upwards [E.open_source.mem_nhds own] with z hz; exact read x z hz
  have dw:mfderiv I I (fun y=>((A x).read (q y)).2.1) x u=w:=congrArg (fun B:((ℝ×ℝ)→L[ℝ](ℝ×ℝ))=>B u) (eqn.mfderiv_eq (I:=I) (I':=I))
  have fee:=(A x).the_original_physical_metric_of_any_smooth_map_tangent_to_the_true_ordinary_sheet_is_exactly_the_pullback_of_its_actual_angular_metric_through_the_same_native_reader (X:=X) (ord x)
  have a:=fee.self_of_nhds q x rfl (qs.contMDiffAt.mdifferentiableAt (by simp)) (Filter.Eventually.of_forall (fun y=>(ord y).1)) u u
  rw [dw,(A x).read_center] at a
  change H.g (q x) (mfderiv I STModel q x u) (mfderiv I STModel q x u)=(A x).actualNativeAngleMetric 0 w w at a
  have standard:=(A x).the_angular_metric_extracted_from_the_actual_ordinary_time_sweep_is_the_standard_positive_pairing_at_its_chosen_unnormalized_clock_origin w w
  have physical := a.trans standard
  change 0<H.g (q x) (mfderiv I STModel q x u) (mfderiv I STModel q x u)
  rw [physical]
  by_contra! h
  have u₁:w.1=0:=by by_contra h₁;nlinarith [sq_pos_of_ne_zero h₁,sq_nonneg w.2]
  have u₂:w.2=0:=by by_contra h₂;nlinarith [sq_pos_of_ne_zero h₂,sq_nonneg w.1]
  exact wn (Prod.ext u₁ u₂)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_section_form_of_the_centered_ordinary_finite_edge_is_positive_definite_because_its_native_angle_derivative_is_the_invertible_actual_chart_row
