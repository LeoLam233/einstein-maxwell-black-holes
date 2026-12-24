import TOD6_OTHER_END_ACTUAL_POINTWISE_PROJECTION_TO_THE_SELECTED_LABELLED_CUT_ALREADY_FORCES_THE_UNIFORM_FORBIDDEN_RADIAL_INTERVAL_AND_UPPER_ANNULUS_FOR_THE_TRUE_COMPACT_MARKED_FAMILY_WITHOUT_A_SECTION_OF_THE_LABEL_MAP
import TOD6_OTHER_END_ACTUAL_JOINT_PHYSICAL_CONTINUITY_OF_THE_GENUINE_DOUBLE_EXPONENTIAL_FOR_ROUGH_COMPACT_MARKS_HOLDS_ON_ONE_WHOLE_OPEN_OFFSET_DISK_AND_NOT_JUST_ALONG_ITS_ZERO_SECTION
import TOD6_OTHER_END_ACTUAL_THE_SAME_RAW_ORDINARY_NULL_ORBITS_OWN_THEIR_CANONICAL_TUBE_TRUE_DOC_HALF_AND_UNIFORM_STATIONARY_SQUARE_BARRIER_AT_ALL_REAL_TIMES_TOGETHER_WITH_THEIR_ORIGINAL_AFFINE_CLOCK_AND_DISK_RATE
import TOD6_OTHER_END_ACTUAL_THE_ROUGH_COMPACT_MARKED_FAMILY_HAS_ONE_FULL_SCREEN_DISK_ON_WHICH_ITS_ACTUAL_MOVING_BASE_AND_ITS_CANONICAL_SECOND_EXPONENTIAL_NULL_ARE_A_CONTINUOUS_PHYSICAL_TANGENT_PHASE_R3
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

def ClassificationInput.OwnsSelectedSectionMarkedAnnulus {P:Type*}
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) (γ:P→ℝ→M) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel):Prop:=
  ∃ R>0,(∀ z:P,∀ r∈Ioc (0:ℝ) R,H.originalMarkedOrbitTube (γ z) L W (E z) (r,(0,0))∉Subtype.val '' H.actualExteriorSectionComponent x₀) ∧
   ∀ rr∈Ioc (0:ℝ) R,∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ → ∀ z:P,∀ r∈Icc (rr/2) rr,
       H.originalMarkedOrbitTube (γ z) L W (E z) (r,(a,0))∈H.outside ∧
       H.originalMarkedOrbitTube (γ z) L W (E z) (r,(a,0))∉Subtype.val '' H.actualExteriorSectionComponent x₀

theorem ClassificationInput.other_end_actual_original_marked_two_exponential_tube_has_a_central_nonreturn_and_an_entire_positive_upper_annulus_free_of_the_actual_selected_section
    (H:ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior) {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (γ:P→ℝ→M) (hb:Continuous (fun z:P => γ z 0)) (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ p:M,∀ t∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) t)
    (hPair:∀ x:P,let b:=γ x 0;H.g b (L b) (W b)≠0) (hSc:∀ x:P,let b:=γ x 0;LightScreen (H.g b) (L b) (E x 0 0) (E x 1 0))
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hΛ:∀ z:P,γ z 0∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    (hT:H.OwnsTrueOriginalTransverseAtAllMarkedTimes γ L W E) (hD:H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E):
    H.OwnsSelectedSectionMarkedAnnulus x₀ γ L W E:=by
  let b:=fun z:P => H.originalMarkedOrbitDisk (γ z) (E z) 0 0
  let N:=fun z:P => H.originalMarkedOrbitTransverse (γ z) L W (E z) (0,0)
  let Ψ:=fun z:P => H.originalMarkedOrbitTube (γ z) L W (E z)
  let Φ:=fun q:(ℝ×ℝ)×P => (⟨(H.originalMarkedOrbitDisk (γ q.2) (E q.2) q.1 0,
    H.originalMarkedOrbitTransverse (γ q.2) L W (E q.2) (q.1,0))⟩:OriginalHorizonPhase M)
  have hBase(z:P):b z=γ z 0:=by
    change H.actualExpBase (γ z 0,genuineScreenDiskLaunch (E z 0 0) (E z 1 0) 0)=γ z 0
    rw [map_zero]
    exact congrArg Prod.fst (H.actualExpPhase_zero_launch (γ z 0))
  have hOld(z:P):b z∈OriginalExteriorSideGerm.point '' closure (H.otherEndActualSeparatedOriginalCut x₀.val):=hBase z ▸ hΛ z
  obtain ⟨hd,hhd,hTrans⟩:=hT
  obtain ⟨eps,heps,η,hη,hSide⟩:=hD
  have hN0:‖(0:ℝ×ℝ)‖<hd:=by simpa only [norm_zero] using hhd
  have hε0:‖(0:ℝ×ℝ)‖≤eps:=by simpa only [norm_zero] using heps.le
  have hOut(z:P):b z∉H.outside:=by
    have hp:=hSide z 0 0 hε0 0 (by simpa only [abs_zero] using hη)
    have hv:Ψ z (0,(0,0))=b z:=H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk (γ z) L W (E z) 0 0
    exact fun h => (lt_irrefl (0:ℝ)) (hp.mp ((congrArg (fun q:M=>q∈H.outside) hv).mpr h))
  obtain ⟨σ,hσ,hPhase⟩:=H.other_end_actual_true_displaced_disk_base_and_same_canonical_second_stage_null_have_joint_physical_phase_continuity_on_a_uniform_disk γ hb L W E hW hPair hSc hSt
  let inc:=fun z:P => ((0:ℝ×ℝ),z)
  have hP:Continuous (Φ ∘ inc):=continuous_iff_continuousAt.mpr (fun z=>
    (hPhase 0 (by simpa only [norm_zero] using hσ) z).comp (f:=inc) (continuous_const.prodMk continuous_id).continuousAt)
  have hc:Continuous b:=(original_horizon_phase_base_continuous (M:=M)).comp (f:=Φ ∘ inc) hP
  have hZ(z:P):ContinuousAt (fun y:P=>((extChartAt STModel (b z)) (b y),chartForward (b z) (b y) (N y))) z:=
    (H.original_horizon_phase_chart_read_continuousAt (b z) (Φ (inc z)) (mem_extChartAt_source _)).comp (f:=Φ ∘ inc) hP.continuousAt
  obtain ⟨R,hR,hNo,hAnn⟩:=H.other_end_actual_original_marked_centers_in_the_projection_of_the_single_selected_cut_closure_have_a_uniform_forbidden_ray_and_full_upper_annulus_without_a_continuous_label_choice
    (E:=ℝ×ℝ) x₀ b N hc hZ hOld hOut (fun z=>(hTrans 0 hN0 z 0).2.2.2.2.2.2.1) (fun z=>(hTrans 0 hN0 z 0).2.2.2.2.2.2.2)
  obtain ⟨d,hd',hJ⟩:=H.other_end_actual_rough_marked_tube_is_jointly_continuous_at_every_offset_inside_one_common_open_radius_in_the_real_spacetime γ hb L W E hW hPair hSc hSt
  let μ:=min R (min d η)/2
  have hm:0<μ:=half_pos (lt_min hR (lt_min hd' hη))
  have hm':μ<min R (min d η):=half_lt_self (lt_min hR (lt_min hd' hη))
  have hmR:μ<R:=hm'.trans_le (min_le_left _ _)
  have hmd:μ<d:=hm'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hmη:μ<η:=hm'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨μ,hm,?_,?_⟩
  · intro z r hr hQ
    obtain ⟨u,⟨v,_,hv⟩,hu⟩:=hQ
    have hCut:Ψ z (r,(0,0))∈range H.cut.inclusion:=by
      have h1:u.val∈range H.cut.inclusion:=by rw [←hv];exact v.property
      exact (congrArg (fun q:M=>q∈range H.cut.inclusion) hu).mp h1
    have hIn:Ψ z (r,(0,0))∈H.outside:=(hSide z 0 0 hε0 r ((abs_of_pos hr.1).symm ▸ hr.2.trans_lt hmη)).mpr hr.1
    exact hNo z r ⟨hr.1,hr.2.trans hmR.le⟩ ⟨hCut,hIn⟩
  · intro rr hrr
    let I:=fun t:(ℝ×ℝ)×(P×Icc (rr/2) rr)=>(((t.2.2.val,t.1):ℝ×(ℝ×ℝ)),t.2.1)
    have hI:Continuous I:=((continuous_subtype_val.comp continuous_snd.snd).prodMk continuous_fst).prodMk continuous_snd.fst
    let G:=fun t:(ℝ×ℝ)×(P×Icc (rr/2) rr)=>Ψ t.2.1 (t.2.2.val,(t.1,0))
    have hpos(q:P×Icc (rr/2) rr):0<q.2.val:=(half_pos hrr.1).trans_le q.2.property.1
    have hBound(q:P×Icc (rr/2) rr):q.2.val≤μ:=q.2.property.2.trans hrr.2
    have hJC(q:P×Icc (rr/2) rr):ContinuousAt G (0,q):=by
      have hN:‖(q.2.val,(0:ℝ×ℝ))‖<d:=by
        rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs,abs_of_pos (hpos q)]
        exact (hBound q).trans_lt hmd
      let J:=fun t:(ℝ×(ℝ×ℝ))×P=>Ψ t.2 (t.1.1,(t.1.2,0))
      have hJq:ContinuousAt J (I (0,q)):=hJ (q.2.val,0) hN q.1
      exact ContinuousAt.comp (g:=J) (f:=I) hJq (hI.continuousAt (x:=(0,q)))
    obtain ⟨δ,hδ,hA⟩:=hAnn rr ⟨hrr.1,hrr.2.trans hmR.le⟩ G hJC (fun q=>
      (hSide q.1 0 0 hε0 q.2.val (by rw [abs_of_pos (hpos q)];exact (hBound q).trans_lt hmη)).mpr (hpos q)) (fun _=>rfl)
    exact ⟨δ,hδ,fun a ha z r hr=>hA a ha (z,⟨r,hr⟩)⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_marked_two_exponential_tube_has_a_central_nonreturn_and_an_entire_positive_upper_annulus_free_of_the_actual_selected_section
