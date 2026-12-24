import TOD6_OTHER_END_ACTUAL_THE_SAME_COMPACT_PHYSICAL_LAMBDA_FRAMES_EXCLUDE_THE_WHOLE_UPPER_OLD_CUT_ANNULUS_R3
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

theorem ClassificationInput.other_end_actual_original_marked_centers_in_the_projection_of_the_single_selected_cut_closure_have_a_uniform_forbidden_ray_and_full_upper_annulus_without_a_continuous_label_choice
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) {X E:Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    (b:X→M) (N:(z:X)→TVec (b z)) (hb:Continuous b)
    (hChart:∀ z:X,ContinuousAt (fun y:X => ((extChartAt STModel (b z)) (b y),chartForward (b z) (b y) (N y))) z)
    (hΛ:∀ z:X,b z∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (hOut:∀ z:X,b z∉H.outside) (hn:∀ z:X,H.g (b z) (N z) (N z)=0)
    (hp:∀ z:X,0<H.g (b z) (N z) (H.timeDirection (b z))):
    ∃ R>0,(∀ z:X,∀ r∈Ioc (0:ℝ) R,H.actualExpBase (b z,r • N z)∉range H.cut.inclusion∩H.outside) ∧
      ∀ rr∈Ioc (0:ℝ) R,∀ Ψ:E×(X×Icc (rr/2) rr)→M,
        (∀ q:X×Icc (rr/2) rr,ContinuousAt Ψ (0,q)) → (∀ q:X×Icc (rr/2) rr,Ψ (0,q)∈H.outside) →
        (∀ q:X×Icc (rr/2) rr,Ψ (0,q)=H.actualExpBase (b q.1,q.2.val • N q.1)) →
        ∃ δ>0,∀ a:E,‖a‖<δ → ∀ q:X×Icc (rr/2) rr,Ψ (a,q)∈H.outside ∧ Ψ (a,q)∉Subtype.val '' H.actualExteriorSectionComponent x₀:=by
  have hEdge(z:X):b z∈closure (range H.cut.inclusion):=by
    obtain ⟨l,hl,he⟩:=hΛ z
    have he':l.point=b z:=he
    have ho:l∉H.otherEndActualSeparatedOriginalCut x₀.val:=by
      rintro ⟨u,_,hu⟩
      have ht:u.val=b z:=hu.symm.trans he'
      exact hOut z ((congrArg (fun q:M=>q∈H.outside) ht).mp u.property)
    have hh:=H.other_end_actual_original_Lambda_label_projects_to_old_cut_closure_and_DOC_frontier x₀.val x₀.property l ⟨hl,ho⟩
    exact (congrArg (fun q:M=>q∈closure (range H.cut.inclusion)) he').mp hh.1
  obtain ⟨R,hR,hForbidden⟩:=H.other_end_actual_compact_original_old_edge_past_null_phase_family_has_one_forbidden_interval b N hb hChart hEdge hOut hn hp
  refine ⟨R,hR,hForbidden,?_⟩
  intro rr hrr Ψ hC hI hEq
  apply H.original_compact_tube_annulus_exclusion x₀ rr Ψ hC hI
  intro q hQ
  obtain ⟨u,⟨t,_,ht⟩,hu⟩:=hQ
  have hIn:Ψ (0,q)∈range H.cut.inclusion:=by
    rw [←hu,←ht]
    exact t.property
  have hNo:=hForbidden q.1 q.2.val ⟨(half_pos hrr.1).trans_le q.2.property.1,q.2.property.2.trans hrr.2⟩
  rw [←hEq q] at hNo
  exact hNo ⟨hIn,hI q⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_marked_centers_in_the_projection_of_the_single_selected_cut_closure_have_a_uniform_forbidden_ray_and_full_upper_annulus_without_a_continuous_label_choice
