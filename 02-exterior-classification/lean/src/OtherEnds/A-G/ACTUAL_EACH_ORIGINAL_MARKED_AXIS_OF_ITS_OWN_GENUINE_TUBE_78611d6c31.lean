import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_IS_APPROACHED_BY_THE_SAME_SECTION_COMPONENT_IN_EVERY_TRUE_LOCAL_INVERSE_TUBE_ROOM_R2
import TOD6_OTHER_END_ACTUAL_ONE_POSITIVE_UNIT_MARGIN_OF_THE_PHYSICAL_CHART_DIFFERENTIAL_PRODUCES_A_TRUE_LOCAL_INVERSE_AND_THE_ACTUAL_FRECHET_NORM_BOUND_OF_ITS_WRITTEN_INVERSE_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_RAW_ORDINARY_NULL_ORBITS_OWN_THEIR_CANONICAL_TUBE_TRUE_DOC_HALF_AND_UNIFORM_STATIONARY_SQUARE_BARRIER_AT_ALL_REAL_TIMES_TOGETHER_WITH_THEIR_ORIGINAL_AFFINE_CLOCK_AND_DISK_RATE
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_NATIVE_TWO_STAGE_TUBE_DEPENDS_CONTINUOUSLY_ON_ITS_ROUGH_MARK_ALONG_THE_ZERO_HEIGHT_AND_ZERO_SCREEN_SECTION_IN_THE_ORIGINAL_PHYSICAL_TOPOLOGY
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

theorem ClassificationInput.other_end_actual_every_native_tube_at_an_axis_projecting_to_the_selected_old_cut_has_true_positive_height_selected_section_starts_in_arbitrarily_small_screen_and_height_windows
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) {P:Type*} (γ:P→ℝ→M) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hA:H.OwnsActualAllTimeOriginalTubeAtlas γ L W E) (hD:H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E)
    (z:P) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl:l∈closure (H.otherEndActualSeparatedOriginalCut x₀.val)) (he:l.point=γ z 0)
    (rb rr:ℝ) (hb:0<rb) (hr:0<rr) (U:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))) (hU:U∈𝓝 l):
    let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
    ∃ q:OriginalGeneratorTubeParameters,‖q.2.1‖<rb ∧ 0<q.1 ∧ q.1<rr ∧ Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x₀ ∧
      ∃ l'∈U∩H.otherEndActualSeparatedOriginalCut x₀.val,l'.point=Ψ q:=by
  let Ψ:=H.originalMarkedOrbitTube (γ z) L W (E z)
  obtain ⟨I,δ,d,C,hδ,hd,_,hAt⟩:=hA
  have h0:‖(0:ℝ×(ℝ×ℝ))‖<δ:=by simpa only [norm_zero] using hδ
  obtain ⟨i,_,hSrc,hJ⟩:=hAt 0 h0 z 0
  obtain ⟨e,hs,hEq⟩:=(horizon_actual_lower_bound_on_the_real_full_jacobian_produces_an_original_local_branch_with_the_written_inverse_derivative_bound Ψ (0:OriginalGeneratorTubeParameters) (γ i 0) d hd
    horizon_generator_original_tube_parameters_finrank hSrc.1 hSrc.2 (fun v hv=>(hJ v hv).1)).1
  have hBase:Ψ 0=γ z 0:=by
    have h:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk (γ z) L W (E z) 0 0
    have b:H.originalMarkedOrbitDisk (γ z) (E z) 0 0=γ z 0:=by
      change H.actualExpBase (γ z 0,genuineScreenDiskLaunch (E z 0 0) (E z 1 0) 0)=γ z 0
      rw [map_zero]
      exact congrArg Prod.fst (H.actualExpPhase_zero_launch (γ z 0))
    exact h.trans b
  obtain ⟨ε,hε,η,hη,hD'⟩:=hD
  let μ:=min (min rb rr) (min ε η)
  have hm:0<μ:=lt_min (lt_min hb hr) (lt_min hε hη)
  let V:=Metric.ball (0:OriginalGeneratorTubeParameters) μ
  obtain ⟨q,hq,l',hOld,hpt,hSect⟩:=H.other_end_actual_original_Lambda_label_in_every_local_inverse_is_approached_by_the_same_labelled_old_component
    x₀ l hl e 0 hs ((hEq hs).trans (hBase.trans he.symm)) V (Metric.ball_mem_nhds _ hm) U hU
  have hq':‖q‖<μ:=by simpa only [V,Metric.mem_ball,dist_zero_right] using hq.1
  have hw:max |q.1| (max ‖q.2.1‖ ‖q.2.2‖)<μ:=by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using hq'
  have hbr:‖q.2.1‖<μ:=(max_lt_iff.mp (max_lt_iff.mp hw).2).1
  have hrr:|q.1|<μ:=(max_lt_iff.mp hw).1
  have hp:e q=Ψ q:=hEq hq.2
  have hS:Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x₀:=(congrArg (fun p:M=>p∈Subtype.val '' H.actualExteriorSectionComponent x₀) hp).mp hSect
  have hIn:Ψ q∈H.outside:=by
    obtain ⟨u,_,hu⟩:=hS
    exact (congrArg (fun p:M=>p∈H.outside) hu).mp u.property
  have hpos:0<q.1:=(hD' z q.2.2 q.2.1 (hbr.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le q.1
    (hrr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).mp hIn
  exact ⟨q,hbr.trans_le ((min_le_left _ _).trans (min_le_left _ _)),hpos,(le_abs_self q.1).trans_lt (hrr.trans_le ((min_le_left _ _).trans (min_le_right _ _))),hS,l',hOld,hpt.trans hp⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_native_tube_at_an_axis_projecting_to_the_selected_old_cut_has_true_positive_height_selected_section_starts_in_arbitrarily_small_screen_and_height_windows
