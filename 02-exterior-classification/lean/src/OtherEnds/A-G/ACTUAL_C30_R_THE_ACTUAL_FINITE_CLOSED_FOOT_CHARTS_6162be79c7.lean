import TOD6_OTHER_END_ACTUAL_EVERY_CHOSEN_RAW_JOINT_FOOT_FLOW_AND_READER_ON_A_TRUE_CORNER_CARRY_THE_FULL_PHYSICAL_SCREEN_PACKAGE_WITHOUT_CHANGING_THE_CUT_OR_ITS_CLOCK_R5
import TOD6_OTHER_END_ACTUAL_EACH_OF_THE_TWO_TRUE_NULL_FACES_AT_A_SELECTED_DOUBLE_HORIZON_EDGE_HAS_ONE_SMOOTH_SPACETIME_FLOW_CHART_AND_A_LEFT_INVERSE_READING_BOTH_THE_ACTUAL_CORNER_LABEL_AND_THE_EXACT_PHYSICAL_CLOCK_R5
import TOD6_OTHER_END_ACTUAL_BOTH_OUTGOING_GENERATOR_COORDINATE_FAMILIES_AT_AN_ACTUAL_SELECTED_CORNER_HAVE_TRUE_SMOOTH_PHYSICAL_EMBEDDINGS_WITH_THE_CORRECT_NATIVE_NULL_CLOCK_AND_THE_SAME_REAL_BOUNDARY_IMMERSION_R5
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_OLD_SPACELIKE_CUT_THROUGH_A_TRUE_SELECTED_DOUBLE_HORIZON_CORNER_HAS_ONE_ACTUAL_DEFINING_FUNCTION_WITH_OPPOSITE_STRICT_CLOCK_DERIVATIVES_ON_ITS_TWO_OUTWARD_NULL_AXES_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_CUT_MEETS_THE_TWO_OUTWARD_SHEETS_AT_SMOOTH_CANDIDATE_CLOCKS_WITH_ONE_SELECTED_NONNEGATIVE_BRANCH_OR_BOTH_AT_THE_IDENTICAL_TRUE_CORNER_EVENT_R4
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

theorem ClassificationInput.the_normalized_physical_foot_charts_of_the_actual_corner_cut_come_from_exactly_the_same_two_generator_flows_and_receive_the_same_root_clocks_on_the_same_open_side
    [MeasurableSpace M] [BorelSpace M] (H:ClassificationInput (M:=M) (S:=S)) (p:M) (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (side:Set M)(sr:∀ᶠ q in 𝓝 p,let w:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side↔D.lowerSpatialContinuation w.2<w.1 ∧ w.1<D.upperSpatialContinuation w.2)
    (K:Set M) (ρ:SpaceTimeModel→ℝ) (r0:ρ (extChartAt STModel p p)=0) (sc:ContDiffAt ℝ ∞ ρ (extChartAt STModel p p))
    (up:0<fderiv ℝ ρ (extChartAt STModel p p) (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0))
    (down:fderiv ℝ ρ (extChartAt STModel p p) (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0)
    (real:∀ᶠ w in 𝓝 (extChartAt STModel p p),ρ w=0↔(extChartAt STModel p).symm w∈K):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p
    let z:=e p
    let L:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let read:=fun w:SpaceTimeModel=>(D.frame.symm (w-z)).2
    ∃(A B:V×ℝ→SpaceTimeModel)(a b:V→ℝ)(U N:SpaceModel→V×ℝ)(G:D.ActualPhysicalFootChart true side)(P:D.ActualPhysicalFootChart false side),
      G.read=(fun q:M=>U (read (e q))) ∧ P.read=(fun q:M=>N (read (e q))) ∧ ρ z=0 ∧
      U 0=0 ∧ N 0=0 ∧
      (∀v:V×ℝ,A v=D.nativeCornerSheetEvent D.upperSpatialContinuation (read (A v)) ∧ B v=D.nativeCornerSheetEvent D.lowerSpatialContinuation (read (B v))) ∧
      (∀ᶠ y in 𝓝 (0:V),A (y,0)=L y ∧ B (y,0)=L y ∧ A (y,a y)∈e.target ∧ B (y,b y)∈e.target ∧
        ρ (A (y,a y))=0 ∧ ρ (B (y,b y))=0 ∧ e.symm (A (y,a y))∈K ∧ e.symm (B (y,b y))∈K) ∧
      A 0=z ∧ B 0=z ∧ ContDiffAt ℝ ∞ (ρ ∘ L) 0 ∧
        ContDiffAt ℝ ∞ (fun y:V=>A (y,a y)) 0 ∧ ContDiffAt ℝ ∞ (fun y:V=>B (y,b y)) 0 ∧
      (∀ᶠ y in 𝓝 (0:V),U (D.spatialActualLip y)=(y,0) ∧ N (D.spatialActualLip y)=(y,0)) ∧
      (∀ᶠ w in 𝓝 (0:SpaceModel),A (U w)=D.nativeCornerSheetEvent D.upperSpatialContinuation w ∧ B (N w)=D.nativeCornerSheetEvent D.lowerSpatialContinuation w ∧
        (w∈D.physicalSpatialJetWindow ↔ 0<(U w).2) ∧ (w∈D.physicalSpatialJetWindow ↔ 0<(N w).2)) ∧
      (∀ᶠ w in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ U w ∧ ContDiffAt ℝ ∞ N w ∧
        (e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation w)∈K ↔ (U w).2=a (U w).1) ∧
        (e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation w)∈K ↔ (N w).2=b (N w).1)) ∧
      (∀ᶠ y in 𝓝 (0:V),U (read (A (y,a y)))=(y,a y) ∧ N (read (B (y,b y)))=(y,b y)) ∧
      a 0=0 ∧ b 0=0 ∧ ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0 ∧
      (∀ᶠ u in 𝓝 ((0:V),(0:ℝ)),(e.symm (A u)∈K ↔ u.2=a u.1) ∧
        (e.symm (B u)∈K ↔ u.2=b u.1)) ∧
      ∀ᶠ y in 𝓝 (0:V),(0≤a y ↔ ρ (L y)≤0) ∧ (0≤b y ↔ 0≤ρ (L y)) ∧
        (0≤a y ∨ 0≤b y) ∧
        (0≤a y ∧ 0≤b y→a y=0 ∧ b y=0 ∧ e.symm (A (y,a y))=D.actualAngularLipImmersion y ∧ e.symm (B (y,b y))=D.actualAngularLipImmersion y):=by
  intro V e z L read
  let u:=D.upperSpatialContinuation
  let l:=D.lowerSpatialContinuation
  obtain ⟨A,U,uZ,natA,auR,uaR,a0,av,al,ar⟩:=D.each_of_the_two_true_null_faces_of_this_selected_corner_owns_one_joint_actual_physical_flow_and_one_reading_map_recovering_both_original_angle_and_genuine_clock_from_each_nearby_spacetime_event future true
  obtain ⟨B,N,nZ,natB,bnR,nbR,b0,bv,bl,br⟩:=D.each_of_the_two_true_null_faces_of_this_selected_corner_owns_one_joint_actual_physical_flow_and_one_reading_map_recovering_both_original_angle_and_genuine_clock_from_each_nearby_spacetime_event future false
  have Areg:ContDiffAt ℝ ∞ A ((0:V),(0:ℝ)):=ar.self_of_nhds.1
  have Breg:ContDiffAt ℝ ∞ B ((0:V),(0:ℝ)):=br.self_of_nhds.1
  have vA:fderiv ℝ A 0 (0,1)=D.nativeCornerSheetNullAxis u 0:=by
    change fderiv ℝ A 0 (0,1)=(1:ℝ) • D.nativeCornerSheetNullAxis u 0 at av
    simpa only [one_smul] using av
  have vB:fderiv ℝ B 0 (0,1)= -D.nativeCornerSheetNullAxis l 0:=by
    change fderiv ℝ B 0 (0,1)=(-1:ℝ) • D.nativeCornerSheetNullAxis l 0 at bv
    simpa only [neg_one_smul] using bv
  have asq:ContDiffAt ℝ ∞ ρ (A 0):=by rw [a0];exact sc
  have bsq:ContDiffAt ℝ ∞ ρ (B 0):=by rw [b0];exact sc
  have fad:0<fderiv ℝ (ρ ∘ A) 0 (0,1):=by
    rw [fderiv_comp 0 (asq.differentiableAt (by simp)) (Areg.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,a0,vA]
    exact up
  have fbd:fderiv ℝ (ρ ∘ B) 0 (0,1)<0:=by
    rw [fderiv_comp 0 (bsq.differentiableAt (by simp)) (Breg.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,b0,vB]
    exact down
  have same:∀ᶠ y in 𝓝 (0:V),A (y,0)=L y ∧ B (y,0)=L y:=by
    filter_upwards [al,bl] with y aa bb;exact ⟨aa.1,bb.1⟩
  have base:ρ (L 0)=0:=by rw [←same.self_of_nhds.1];exact (congrArg ρ a0).trans r0
  obtain ⟨a,b,az,bz,asmooth,bsmooth,geo,choose⟩:=two_actual_outward_sheet_parametrizations_with_one_common_corner_and_one_physical_spacelike_cut_select_their_admissible_intersection_by_the_same_cut_value_and_switch_only_at_the_true_shared_lip (0:V) A B L ρ same base (asq.comp _ Areg) (bsq.comp _ Breg) fad fbd
  have ta:Tendsto A (𝓝 ((0:V),(0:ℝ))) (𝓝 z):=by simpa only [←Prod.zero_eq_mk,a0] using Areg.continuousAt.tendsto
  have tb:Tendsto B (𝓝 ((0:V),(0:ℝ))) (𝓝 z):=by simpa only [←Prod.zero_eq_mk,b0] using Breg.continuousAt.tendsto
  have ue:Tendsto U (𝓝 (0:SpaceModel)) (𝓝 (0:V×ℝ)):=by simpa only [uZ] using auR.self_of_nhds.1.continuousAt.tendsto
  have ne:Tendsto N (𝓝 (0:SpaceModel)) (𝓝 (0:V×ℝ)):=by simpa only [nZ] using bnR.self_of_nhds.1.continuousAt.tendsto
  have ta':Tendsto (fun y:V=>(y,a y)) (𝓝 (0:V)) (𝓝 (0:V×ℝ)):=by
    simpa only [id_eq,az,←Prod.zero_eq_mk] using (continuousAt_id.prodMk asmooth.continuousAt).tendsto
  have tb':Tendsto (fun y:V=>(y,b y)) (𝓝 (0:V)) (𝓝 (0:V×ℝ)):=by
    simpa only [id_eq,bz,←Prod.zero_eq_mk] using (continuousAt_id.prodMk bsmooth.continuousAt).tendsto
  have rows:∀ᶠ c in 𝓝 (0:V×ℝ),(e.symm (A c)∈K ↔ c.2=a c.1) ∧ (e.symm (B c)∈K ↔ c.2=b c.1):=by
    filter_upwards [geo,ta.eventually real,tb.eventually real] with c eq la lb
    exact ⟨la.symm.trans eq.1,lb.symm.trans eq.2⟩
  let I₀:=fun y:V=>(y,(0:ℝ))
  have it:Tendsto I₀ (𝓝 (0:V)) (𝓝 (0:V×ℝ)):=(continuous_id.prodMk continuous_const).tendsto (0:V)
  have reads(y:V):read (L y)=D.spatialActualLip y:=by
    change (D.frame.symm ((z+D.frame (D.timeActualLip y,D.spatialActualLip y))-z)).2=D.spatialActualLip y
    rw [add_sub_cancel_left,D.frame.symm_apply_apply]
  have ma:ContDiffAt ℝ ∞ (fun y:V=>(y,a y)) 0:=contDiffAt_id.prodMk asmooth
  have mb:ContDiffAt ℝ ∞ (fun y:V=>(y,b y)) 0:=contDiffAt_id.prodMk bsmooth
  have ca:((0:V),a 0)=(0:V×ℝ):=Prod.ext rfl az
  have cb:((0:V),b 0)=(0:V×ℝ):=Prod.ext rfl bz
  have as':ContDiffAt ℝ ∞ (fun y:V=>A (y,a y)) 0:=by apply ContDiffAt.comp 0 _ ma;rw [ca];exact Areg
  have bs':ContDiffAt ℝ ∞ (fun y:V=>B (y,b y)) 0:=by apply ContDiffAt.comp 0 _ mb;rw [cb];exact Breg
  have tuple:=D.same_box_lip_actual_spatial_time_and_side_near_center.self_of_nhds
  have ls:ContDiffAt ℝ ∞ L 0:=contDiffAt_const.add (D.frame.contDiff.contDiffAt.comp 0 (tuple.2.1.prodMk tuple.1))
  have l0:L 0=z:=same.self_of_nhds.1.symm.trans a0
  have ds:ContDiffAt ℝ ∞ (ρ ∘ L) 0:=by apply ContDiffAt.comp 0 _ ls;rw [l0];exact sc
  obtain ⟨G,_,gr⟩:=D.each_given_original_spacetime_chart_and_foot_inverse_of_one_real_corner_face_retain_the_very_same_flow_and_reader_when_the_full_selected_closed_collar_metric_is_attached future true side sr A U uZ natA auR uaR a0 al ar
  obtain ⟨P,_,pr⟩:=D.each_given_original_spacetime_chart_and_foot_inverse_of_one_real_corner_face_retain_the_very_same_flow_and_reader_when_the_full_selected_closed_collar_metric_is_attached future false side sr B N nZ natB bnR nbR b0 bl br
  refine ⟨A,B,a,b,U,N,G,P,gr,pr,r0,uZ,nZ,fun v=>⟨natA v,natB v⟩,?_,a0,b0,ds,as',bs',?_,?_,?_,?_,az,bz,asmooth,bsmooth,?_,?_⟩
  · filter_upwards [same,ta'.eventually ar,tb'.eventually br,choose,ta'.eventually rows,tb'.eventually rows] with y l av bv c ua nb
    exact ⟨l.1,l.2,av.2.1,bv.2.1,c.1,c.2.1,ua.1.mpr rfl,nb.2.mpr rfl⟩
  · filter_upwards [al,bl,it.eventually uaR,it.eventually nbR] with y Astart Bstart ea eb
    have la:A (y,0)=L y:=Astart.1
    have lb:B (y,0)=L y:=Bstart.1
    have pa:U (read (A (y,0)))=(y,0):=ea.1
    have pb:N (read (B (y,0)))=(y,0):=eb.1
    rw [la,reads] at pa;rw [lb,reads] at pb;exact ⟨pa,pb⟩
  · filter_upwards [auR,bnR,ue.eventually uaR,ne.eventually nbR] with w vi wi ua nb
    have xA:read (A (U w))=w:=vi.2
    have xB:read (B (N w))=w:=wi.2
    have eqA:A (U w)=D.nativeCornerSheetEvent D.upperSpatialContinuation (read (A (U w))):=natA _
    have eqB:B (N w)=D.nativeCornerSheetEvent D.lowerSpatialContinuation (read (B (N w))):=natB _
    have pA:read (A (U w))∈D.physicalSpatialJetWindow ↔ 0<(U w).2:=ua.2
    have pB:read (B (N w))∈D.physicalSpatialJetWindow ↔ 0<(N w).2:=nb.2
    rw [xA] at eqA pA;rw [xB] at eqB pB;exact ⟨eqA,eqB,pA,pB⟩
  · filter_upwards [auR,bnR,ue.eventually rows,ne.eventually rows] with w vr hr g h'
    have j:A (U w)=D.nativeCornerSheetEvent D.upperSpatialContinuation w:=by
      have z' := natA (U w)
      change A (U w)=D.nativeCornerSheetEvent D.upperSpatialContinuation (read (A (U w))) at z'
      rw [show read (A (U w))=w from vr.2] at z';exact z'
    have k:B (N w)=D.nativeCornerSheetEvent D.lowerSpatialContinuation w:=by
      have z' := natB (N w)
      change B (N w)=D.nativeCornerSheetEvent D.lowerSpatialContinuation (read (B (N w))) at z'
      rw [show read (B (N w))=w from hr.2] at z';exact z'
    refine ⟨vr.1,hr.1,?_,?_⟩
    · rw [←j];exact g.1
    · rw [←k];exact h'.2
  · filter_upwards [ta'.eventually uaR,tb'.eventually nbR] with y y1 y2
    exact ⟨y1.1,y2.1⟩
  · filter_upwards [geo,ta.eventually real,tb.eventually real] with u eq ga gb
    exact ⟨ga.symm.trans eq.1,gb.symm.trans eq.2⟩
  · filter_upwards [choose] with y k
    obtain ⟨_,_,aa,bb,one,last⟩:=k
    refine ⟨aa,bb,one,?_⟩
    intro pair
    obtain ⟨a0',b0',aHit,bHit⟩:=last pair
    exact ⟨a0',b0',congrArg e.symm aHit,congrArg e.symm bHit⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_normalized_physical_foot_charts_of_the_actual_corner_cut_come_from_exactly_the_same_two_generator_flows_and_receive_the_same_root_clocks_on_the_same_open_side
