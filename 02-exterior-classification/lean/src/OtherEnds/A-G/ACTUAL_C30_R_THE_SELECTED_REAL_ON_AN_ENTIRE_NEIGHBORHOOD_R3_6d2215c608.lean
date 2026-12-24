import TOD6_OTHER_END_ACTUAL_EITHER_ORDINARY_SIDE_OF_THE_TRUE_SMOOTHED_FINITE_FACE_IN_ITS_ORIGINAL_TEMPORAL_CHART_HAS_ONE_SMOOTH_ANGULAR_CUT_AND_THE_TRUE_SHEET_READS_IT_BACK_R2
import TOD6_OTHER_END_ACTUAL_AN_ACTUAL_SELECTED_ORDINARY_HORIZON_LABEL_HAS_ONE_PERSISTENT_PROJECTION_WINDOW_AND_ITS_ENTIRE_PHYSICAL_CLOSED_SIDE_GERM_IS_THE_TRUE_EXTERIOR_CLOSURE
import TOD6_OTHER_END_ACTUAL_AN_ORDINARY_TRUE_HORIZON_POINT_HAS_A_SINGLE_PHYSICAL_SHEET_ON_ONE_OPEN_AMBIENT_NEIGHBORHOOD_AND_EVERY_EDGE_POINT_ON_IT_LIES_IN_THE_ORIGINAL_EXTERIOR_CLOSURE
import TOD6_OTHER_END_ACTUAL_THE_TRUE_RELATIVE_ANGLE_CHART_OF_A_PHYSICAL_CORNER_SECTION_LIFTS_TO_THE_SEPARATED_EDGE_AT_THE_SAME_ORIGINAL_LABEL_WITH_BOTH_FOOT_READERS_R7
import TOD6_OTHER_END_ACTUAL_A_PHYSICAL_SECTION_ANGLE_CHART_TRANSFERS_TO_THE_ACTUAL_DISTINGUISHED_SEPARATED_EDGE_FROM_MERE_EQUALITY_OF_THEIR_LOCAL_SET_GERMS_R5
import TOD6_OTHER_END_ACTUAL_TWO_ACTUAL_RECIPROCAL_LABEL_GERMS_WITH_AN_EXACT_SECTION_IMAGE_CONSTRUCT_A_TRUE_HOMEOMORPHISM_BETWEEN_AN_OPEN_SCREEN_AND_A_RELATIVELY_OPEN_PART_OF_THAT_SAME_PHYSICAL_SECTION_R2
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

theorem ClassificationInput.the_smooth_actual_ordinary_finite_edge_has_a_centered_angular_chart_whose_labelled_inverse_is_on_an_open_neighborhood_its_same_implicit_smooth_time_graph_in_original_spacetime
    (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (m:M)
    (upper:Bool)(ord:l.point∈(if upper then H.Hplus else H.Hminus)) (ps:l.point∈(extChartAt STModel m).source)
    (F:OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)(h:SpaceModel→ℝ)(Γ:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))):
    let p:=l.point;let e:=extChartAt STModel m;let K:Set M:={w|∃a:SpaceModel,(h a,a)∈F.source ∧ F (h a,a)=e w}
    p∈K→(∀ᶠ w in 𝓝 p,w∈K→let x:=e w;let q:=F.symm x
       ContDiffAt ℝ ∞ F.symm x ∧ ContDiffAt ℝ ∞ h q.2 ∧ ∃c>0,∀v:SpaceTimeModel,‖v‖=1→
        chartB (coordTensor H.g m) x v v≤0→chartB (coordTensor H.g m) x v (writtenTime H.timeDirection m x)≤0→
        let a:=fderiv ℝ F.symm x v;c≤a.1-fderiv ℝ h q.2 a.2)→
     (∀ᶠ l' in 𝓝 l,l'∈Γ↔l'.point∈K∩(H.HplusClosed∪H.HminusClosed))→
     let J:=if upper then H else H.horizonTimeReverse
     ∃A:OriginalNormalizedSmoothNullLeafRoom J p,∃(U:Set (ℝ×ℝ))(N:Set Γ),IsOpen U ∧ IsOpen N ∧ (∃w:N,w.val.val=l) ∧
       ∃(i:U≃ₜN)(y₀:U)(b:(ℝ×ℝ)→ℝ),y₀.val=0 ∧ (i y₀).val.val=l ∧ b 0=0 ∧
         (∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ b y) ∧
         (∀y:U,(A.read (i y).val.val.point).2.1=y.val) ∧
         (∀ᶠ y:U in 𝓝 y₀,(i y).val.val.point=A.toPhysical (b y.val,(y.val,0))):=by
  intro p e K pk paid comp J
  let face:=if upper then H.HplusClosed else H.HminusClosed
  let π:=@OriginalExteriorSideGerm.point M _ (originalExteriorSideLabels H.outside)
  obtain ⟨A,b,b0,q0,rm,inv⟩:=H.either_ordinary_sheet_of_the_actual_finite_face_smoothed_in_its_own_native_temporal_chart_has_an_actual_two_dimensional_smooth_graph_in_its_own_physical_generator_room p m upper ord ps F h pk paid
  let R:=fun x:M=>(A.read x).2.1
  let Q:=fun y:ℝ×ℝ=>A.toPhysical (b y,(y,0))
  have one:l.point∈H.Hplus ∨ l.point∈H.Hminus:=by cases upper <;> first | exact Or.inr ord | exact Or.inl ord
  obtain ⟨W,V,wo,wp,_,_,_,cl,lo,ll,uv,back,_⟩:=H.each_genuine_original_ordinary_horizon_label_has_an_actual_single_projection_window_whose_closed_physical_side_agrees_with_the_entire_original_exterior_closure_near_the_point l one
  have parts:=H.near_each_actual_ordinary_horizon_label_the_union_of_the_two_closed_horizons_is_the_one_genuine_selected_sheet_and_every_such_point_is_in_the_true_exterior_closure p upper ord
  let Edge:=K∩closure V∩(H.HplusClosed∪H.HminusClosed)
  have qz:Q 0=p:=q0
  have qs:Tendsto Q (𝓝 0) (𝓝 p):=by simpa only [qz] using (show ContinuousAt Q 0 from rm.self_of_nhds.2.1.continuousAt).tendsto
  have sou:∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContinuousAt Q y ∧ Q y∈Edge ∧ R (Q y)=y:=by
    filter_upwards [rm,qs.eventually parts,qs.eventually cl] with y q f s
    have m:Q y∈face:=q.2.2.2.1
    exact ⟨q.2.1.continuousAt,⟨⟨q.2.2.1,s.mpr (f.2.1 m)⟩,f.2.2.mpr m⟩,congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.1) q.2.2.2.2⟩
  have tar:∀ᶠ x in 𝓝 (Q 0),ContinuousAt R x ∧ (x∈Edge→Q (R x)=x):=by
    rw [qz];filter_upwards [A.smooth_read,inv,parts] with x rs ix part
    exact ⟨rs.continuousAt.snd.fst,fun here=>ix here.1.1 (part.2.2.mp here.2)⟩
  obtain ⟨U,C,uo,_,co,cp,fwd,fp,rp⟩:=actual_mutually_inverse_physical_screen_germs_give_an_honest_homeomorphism_onto_a_relatively_open_neighborhood_in_the_original_cut_horizon_intersection Edge 0 Q R sou.self_of_nhds.2.2 sou.self_of_nhds.2.1 sou tar
  let Z:=π ⁻¹' (K∩(H.HplusClosed∪H.HminusClosed))
  have re(y:U):R (fwd y).val.val=y.val:=by
    have a:=rp (fwd y)
    rw [fwd.symm_apply_apply] at a;exact a.symm
  obtain ⟨U',C',oU,oC,⟨x,cx⟩,iso,u,d⟩:=an_open_angle_chart_of_a_physical_section_edge_lifts_to_the_actual_selected_separated_label_through_the_persistent_true_side_and_preserves_both_physical_foot_readings π l V W K H.HplusClosed H.HminusClosed _ wo wp lo ll uv back R R ⟨U,C,uo,co,⟨⟨⟨Q 0,sou.self_of_nhds.2.1⟩,cp⟩,qz⟩,fwd,fun y _=>re y,fun y _=>re y⟩
  have both(y:U'):R (π (iso y).val.val)=y.val:=by
    have loc:(π (iso y).val.val)∈K∩(H.HplusClosed∪H.HminusClosed):=(iso y).val.property
    exact loc.2.elim (fun h=>u y h) (fun h=>d y h)
  obtain ⟨U₁,C₁,o₁,o₂,atL,i,pos,_⟩:=the_angle_chart_of_the_extended_local_graph_transfers_to_the_actual_distinguished_separated_edge_from_equality_of_set_germs_at_its_original_label_without_identifying_the_two_global_sets Z Γ l (comp.mono (fun _ a=>a.symm)) Set.univ Set.univ (R ∘ π) (R ∘ π) U' C' oU oC x cx iso (fun y _=>both y) (fun y _=>both y)
  obtain ⟨w,hw⟩:=atL
  let y₀:=i.symm w
  have il:(i y₀).val.val=l:=by rw [show i y₀=w from i.apply_symm_apply w];exact hw
  have re(y:U₁):R (π (i y).val.val)=y.val:=pos y (Set.mem_univ _)
  have at0:y₀.val=0:=by
    rw [←re y₀,il];change (A.read p).2.1=0;exact congrArg (fun a:OriginalGeneratorTubeParameters=>a.2.1) A.read_center
  have pc:Continuous π:=OriginalExteriorSideGerm.point_continuous
  let L:=fun y:U₁=>(i y).val.val
  have lc:Continuous L:=continuous_subtype_val.comp (continuous_subtype_val.comp i.continuous)
  have lt:Tendsto L (𝓝 y₀) (𝓝 l):=il ▸ lc.continuousAt.tendsto
  have pt:Tendsto (π ∘ L) (𝓝 y₀) (𝓝 p):=(pc.tendsto l).comp lt
  refine ⟨A,U₁,C₁,o₁,o₂,⟨w,hw⟩,i,y₀,b,at0,il,b0,rm.mono (fun _ a=>a.1),re,?_⟩
  filter_upwards [lt.eventually comp,pt.eventually parts,pt.eventually inv] with y g parts h
  have inΓ:L y∈Γ:=(i y).val.property
  obtain ⟨memK,edge⟩:=g.mp inΓ
  have k:=h memK (parts.2.2.mp edge)
  change π (L y)=Q y.val
  have rd:R (π (L y))=y.val:=re y
  exact k.symm.trans (congrArg Q rd)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_smooth_actual_ordinary_finite_edge_has_a_centered_angular_chart_whose_labelled_inverse_is_on_an_open_neighborhood_its_same_implicit_smooth_time_graph_in_original_spacetime
