import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_SECTION_FORM_ON_THE_ACTUAL_ORDINARY_EDGE_IS_POSITIVE_DEFINITE_BY_ITS_INVERTIBLE_NATIVE_ANGULAR_CHART_R5
import C30RSeatEndsOrdinaryAction
import TOD6_OTHER_END_ACTUAL_C30R_THE_REAL_STATIONARY_ACTION_ON_THE_ORIGINAL_COMPACT_ORDINARY_EDGE_IS_AN_ALL_TIME_ISOMETRY_OF_THE_ACTUAL_SECTION_METRIC_WITHOUT_AN_INVARIANT_SECTION_R5
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- In every sign-pure actual component the produced all-real stationary
generator-label action preserves the physical pullback metric itself.
The section need not be preserved by the four-dimensional stationary action. -/
theorem actual_ordinary_component_has_a_positive_physical_screen_metric_and_its_all_time_stationary_isometries
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) :
    let C:=c.val
    let q:=fun l:C=>l.val.val.point
    let J:=if up then H else H.horizonTimeReverse
    ∃(A:(i:C)→OriginalNormalizedSmoothNullLeafRoom J (q i))
      (e:C→OpenPartialHomeomorph C (ℝ×ℝ))(B:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C),
      letI : ChartedSpace (ℝ×ℝ) C:=B
      let I:=𝓘(ℝ,ℝ×ℝ)
      let γ:=H.actualOrdinarySectionForm q
      IsManifold I ∞ C ∧ (∀i,chartAt (ℝ×ℝ) i=e i) ∧
      (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      (∀i,∀ᶠ w:ℝ×C in 𝓝 ((0:ℝ),i),P w.1 w.2∈(e i).source ∧
         e i (P w.1 w.2)=((A i).read (J.flow.eval w.1 (q w.2))).2.1) ∧
      ContMDiff I STModel ∞ q ∧ ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P w.1 w.2) ∧
      (∀x (u:TangentSpace I x),u≠0 → 0<γ x u u) ∧
      (∀x,Injective (mfderiv I STModel q x)) ∧
      ∀s,ContMDiff I I ∞ (P s) ∧ ∀x (u v:TangentSpace I x),
        γ (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x v)=γ x u v := by
  classical
  intro C q J
  obtain ⟨A,e,B,P,man,chart,reads,tgt,zero,law,inv,joint,times,phys,loc⟩:=
    sign_pure_physical_component_has_smooth_all_time_generator_action R c up ord
  letI nativeChart : ChartedSpace (ℝ×ℝ) ↥C:=B
  letI nativeManifold : IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  obtain ⟨l,eq⟩:=c.property
  have all:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  have compact:IsCompact C:=by change IsCompact c.val;rw [←eq];exact all.2.1
  let compactC : CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  letI : CompactSpace ↥C:=compactC
  have ofJ(x:C) : q x∈J.Hplus := by
    have hp:=ord x.val x.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
  have equation:=@ClassificationInput.the_real_stationary_action_on_the_actual_selected_ordinary_finite_edge_preserves_the_same_physical_pullback_metric_of_its_true_section_at_every_real_time
      M S _ _ _ _ _ _ J ↥C _ B man compactC q ofJ A e chart reads tgt P zero law loc
  have same:J.g=H.g:=by cases up <;> rfl
  have eqform(x:C)(u v:TangentSpace 𝓘(ℝ,ℝ×ℝ) x):J.actualOrdinarySectionForm q x u v=H.actualOrdinarySectionForm q x u v:=by
    change J.g (q x) _ _=H.g (q x) _ _
    rw [same]
  have posJ:=@ClassificationInput.the_true_section_form_of_the_centered_ordinary_finite_edge_is_positive_definite_because_its_native_angle_derivative_is_the_invertible_actual_chart_row
    M S _ _ _ _ _ _ J ↥C _ B man q ofJ A e chart reads phys
  let I:=𝓘(ℝ,ℝ×ℝ)
  have pos(x:C)(u:TangentSpace I x)(nu:u≠0) : 0<H.actualOrdinarySectionForm q x u u:=
    lt_of_lt_of_eq (posJ x u nu) (eqform x u u)
  have inj(x:C) : Injective (mfderiv I STModel q x):=by
    let D : (ℝ×ℝ)→L[ℝ]SpaceTimeModel := mfderiv I STModel q x
    intro a b ab
    by_contra ne
    have pc:=pos x (a-b) (sub_ne_zero.mpr ne)
    let G : SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ := H.g (q x)
    change 0<G (D (a-b)) (D (a-b)) at pc
    change D a=D b at ab
    have h:D (a-b)=0 := (D.map_sub a b).trans ((congrArg (fun k:SpaceTimeModel=>k-D b) ab).trans (sub_self _))
    have no:G (D (a-b)) (D (a-b))=0 := by calc
      G (D (a-b)) (D (a-b)) = G (D (a-b)) (0:SpaceTimeModel) := congrArg (fun v:SpaceTimeModel=>G (D (a-b)) v) h
      _ = 0 := (G (D (a-b))).map_zero
    exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_eq pc no)
  refine ⟨A,e,B,P,man,chart,zero,law,loc,phys,joint,pos,inj,?_⟩
  intro s
  refine ⟨times s,?_⟩
  intro x u v
  exact (eqform _ _ _).symm.trans (((equation.2.2 s).2 x u v).trans (eqform _ _ _))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_ordinary_component_has_a_positive_physical_screen_metric_and_its_all_time_stationary_isometries
