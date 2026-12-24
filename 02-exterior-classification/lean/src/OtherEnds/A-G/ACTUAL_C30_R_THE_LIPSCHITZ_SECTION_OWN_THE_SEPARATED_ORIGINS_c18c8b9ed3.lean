import TOD6_OTHER_END_ACTUAL_TWO_ACTUAL_SMOOTH_BRANCHES_COINCIDING_AT_THEIR_TRUE_ZERO_SWITCH_GIVE_A_SINGLE_LOCALLY_LIPSCHITZ_SECTION_ON_A_POSITIVE_ANGULAR_BALL_R2
import TOD6_OTHER_END_ACTUAL_SELECTED_SIDE_TRUE_HPLUS_HMINUS_NATIVE_GRAPHS_AND_NONNEGATIVE_GAP_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_FINITE_SECTION_CLOCKS_AND_ALL_ORIGINAL_PHYSICAL_FACE_READINGS_ARE_REALIZED_BY_THE_EXACT_SAME_PAIR_OF_NORMALIZED_CLOSED_FOOT_CHARTS
import TOD6_OTHER_END_ACTUAL_POSITIVE_NATIVE_GAP_RETURNS_BOTH_TRUE_ORDINARY_HORIZONS_IN_THIS_SELECTED_CLOSED_SIDE_R2
import TOD6_OTHER_END_ACTUAL_EVERY_POINT_OF_THE_TRUE_COMMON_ANGULAR_LIP_IS_AN_ACTUAL_DOUBLE_HORIZON_EVENT_IN_THE_CLOSURE_OF_THIS_SPECIFIC_SELECTED_OPEN_SIDE_AND_THE_NATIVE_ANGULAR_READER_IS_ITS_LEFT_INVERSE_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_lipschitz_angular_parameter_and_both_reciprocal_germs_of_the_actual_finite_face_own_the_actual_normalized_physical_readers_of_every_point
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (side:Set M)
    (sr:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2)
    (K:Set M) (θ:SpaceTimeModel→ℝ) (center:θ (extChartAt STModel p p)=0) (sm:ContDiffAt ℝ ∞ θ (extChartAt STModel p p))
    (up:0<fderiv ℝ θ (extChartAt STModel p p) (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0))
    (down:fderiv ℝ θ (extChartAt STModel p p) (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0)
    (real:∀ᶠ w in 𝓝 (extChartAt STModel p p),θ w=0↔(extChartAt STModel p).symm w∈K):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p;let z:=e p
    let L:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let read:=fun w:SpaceTimeModel=>(D.frame.symm (w-z)).2
    ∃(A B:V×ℝ→SpaceTimeModel)(a b:V→ℝ)(U N:SpaceModel→V×ℝ)(G:D.ActualPhysicalFootChart true side)(P:D.ActualPhysicalFootChart false side),
      let Q:=fun y:V=>if θ (L y)≤0 then e.symm (A (y,a y)) else e.symm (B (y,b y))
      G.read=(fun q:M=>U (read (e q))) ∧ P.read=(fun q:M=>N (read (e q))) ∧ Q 0=p ∧ U 0=0 ∧ N 0=0 ∧ (if θ (L 0)≤0 then A ((0:V),a 0) else B ((0:V),b 0))=z ∧ (∃(r:ℝ)(k:NNReal),0<r ∧ LipschitzOnWith k (fun y:V=>if θ (L y)≤0 then A (y,a y) else B (y,b y)) (ball 0 r)) ∧
      (∀ᶠ w in 𝓝 (0:SpaceModel),ContDiffAt ℝ ∞ U w ∧ ContDiffAt ℝ ∞ N w) ∧
            (∀ᶠ y in 𝓝 (0:V),Q y∈K ∧ Q y∈closure side ∧ (Q y∈H.HplusClosed ∨ Q y∈H.HminusClosed) ∧
        (Q y∈H.HplusClosed→(U (read (e (Q y)))).1=y) ∧ (Q y∈H.HminusClosed→(N (read (e (Q y)))).1=y)) ∧
      (∀ᶠ q in 𝓝 p,q∈closure side→q∈K→
        (q∈H.HplusClosed→Q (U (read (e q))).1=q) ∧ (q∈H.HminusClosed→Q (N (read (e q))).1=q) ∧
        (q∈H.HplusClosed→q∈H.HminusClosed→U (read (e q))=N (read (e q)) ∧ (U (read (e q))).2=0)):=by
  classical
  intro V e z L read
  obtain ⟨A,B,a,b,U,N,G,P,gr,pr,_,uz,nz,rep,orig,a0,b0,ds,as',bs',lip,recon,reg,atRoot,az,bz,_,_,_,choice⟩:=H.the_normalized_physical_foot_charts_of_the_actual_corner_cut_come_from_exactly_the_same_two_generator_flows_and_receive_the_same_root_clocks_on_the_same_open_side p D future side sr K θ center sm up down real
  let α:=fun y:V=>A (y,a y)
  let β:=fun y:V=>B (y,b y)
  let Q:=fun y:V=>if θ (L y)≤0 then e.symm (α y) else e.symm (β y)
  have jz:α 0=z:=by change A ((0:V),a 0)=z;rw [az];exact a0
  have kz:β 0=z:=by change B ((0:V),b 0)=z;rw [bz];exact b0
  have lz:L 0=z:=orig.self_of_nhds.1.symm.trans a0
  have hz:θ (L 0)=0:=by rw [lz];exact center
  have xz:read z=0:=by change (D.frame.symm (z-z)).2=0;rw [sub_self,map_zero];rfl
  have xc:Continuous read:=continuous_snd.comp (D.frame.symm.continuous.comp (continuous_id.sub continuous_const))
  have t₁:Tendsto (fun y:V=>read (α y)) (𝓝 0) (𝓝 (0:SpaceModel)):=((xz ▸ xc.tendsto z):Tendsto read (𝓝 z) (𝓝 0)).comp (jz ▸ as'.continuousAt.tendsto)
  have t₂:Tendsto (fun y:V=>read (β y)) (𝓝 0) (𝓝 (0:SpaceModel)):=((xz ▸ xc.tendsto z):Tendsto read (𝓝 z) (𝓝 0)).comp (kz ▸ bs'.continuousAt.tendsto)
  have pos:=D.both_continued_physical_faces_over_every_nearby_positive_spatial_gap_own_the_actual_same_selected_side_label_through_its_own_closure side sr
  have edge:=D.each_point_of_its_real_common_lip_belongs_to_the_closure_of_the_same_selected_side_and_to_both_original_horizons_and_its_native_angle_reads_back_exactly side sr
  have gate:=D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
  have qz:Q 0=p:=by simp only [Q,hz,le_refl,ite_true,jz];exact e.left_inv (mem_extChartAt_source p)
  have glue:∀ᶠ y in 𝓝 (0:V),θ (L y)=0→α y=β y:=by
    filter_upwards [choice,orig] with y c og
    intro eq
    obtain ⟨az',bz',_,_⟩:=c.2.2.2 ⟨c.1.mpr eq.le,c.2.1.mpr eq.ge⟩
    change A (y,a y)=B (y,b y)
    rw [az',bz',og.1,og.2.1]
  have lc:=three_actual_smooth_angular_germs_with_two_branch_maps_agreeing_on_the_same_zero_height_germ_give_one_uniform_lipschitz_section_on_a_positive_open_ball_with_no_regularity_of_the_switch_set (0:V) (θ ∘ L) α β (ds.of_le (by simp)) (as'.of_le (by simp)) (bs'.of_le (by simp)) glue
  have written:(if θ (L 0)≤0 then A ((0:V),a 0) else B ((0:V),b 0))=z:=by simp only [hz,le_refl,ite_true];exact jz
  refine ⟨A,B,a,b,U,N,G,P,gr,pr,qz,uz,nz,written,lc,reg.mono (fun _ w=>⟨w.1,w.2.1⟩),?_,?_⟩
  · filter_upwards [choice,orig,atRoot,edge,t₁.eventually recon,t₂.eventually recon,t₁.eventually pos,t₂.eventually pos,t₁.eventually gate,t₂.eventually gate] with y c defn root dbl ga gb pa pb wa wb
    obtain ⟨la,lb,tarA,tarB,zA,zB,memA,memB⟩:=defn
    have eqA:α y=D.nativeCornerSheetEvent D.upperSpatialContinuation (read (α y)):=(rep (y,a y)).1
    have eqB:β y=D.nativeCornerSheetEvent D.lowerSpatialContinuation (read (β y)):=(rep (y,b y)).2
    have u0:U (read (α y))=(y,a y):=root.1
    have n0:N (read (β y))=(y,b y):=root.2
    change Q y∈K ∧ Q y∈closure side ∧ (Q y∈H.HplusClosed ∨ Q y∈H.HminusClosed) ∧ (Q y∈H.HplusClosed→(U (read (e (Q y)))).1=y) ∧ (Q y∈H.HminusClosed→(N (read (e (Q y)))).1=y)
    rcases lt_trichotomy (θ (L y)) 0 with neg|zero|positive
    · have aN:a y≠0:=by intro za;rw [za,la] at zA;exact neg.ne zA
      have ak:0<a y:=lt_of_le_of_ne (c.1.mpr neg.le) (Ne.symm aN)
      have aw:read (α y)∈D.physicalSpatialJetWindow:=ga.2.2.1.mpr (by rw [u0];exact ak)
      have gap:=wa.mpr aw
      have closed:Q y=e.symm (α y):=by simp only [Q,neg.le,ite_true]
      have ok:=pa gap
      have sep:=D.the_two_original_height_events_over_the_same_selected_positive_gap_lie_on_the_two_distinct_physical_open_faces_of_the_bare_spacetime (read (α y)) aw gap
      rw [closed];refine ⟨memA,?_,Or.inl ?_,?_,?_⟩
      · exact (congrArg e.symm eqA).symm ▸ ok.1
      · exact (congrArg e.symm eqA).symm ▸ sep.1.1
      · intro _;rw [e.right_inv tarA];exact congrArg Prod.fst u0
      · intro no;exact False.elim (sep.1.2 ((congrArg e.symm eqA) ▸ no))
    · have q0:Q y=e.symm (α y):=by simp only [Q,zero,le_refl,ite_true]
      obtain ⟨aZero,bZero,AE,BE⟩:=c.2.2.2 ⟨c.1.mpr zero.le,c.2.1.mpr zero.ge⟩
      have bo:e.symm (α y)=e.symm (β y):=AE.trans BE.symm
      rw [q0];refine ⟨memA,AE.symm ▸ dbl.1,Or.inl (AE.symm ▸ dbl.2.1),?_,?_⟩
      · intro _;rw [e.right_inv tarA];exact congrArg Prod.fst u0
      · intro _;rw [bo,e.right_inv tarB];exact congrArg Prod.fst n0
    · have bN:b y≠0:=by intro zb;rw [zb,lb] at zB;exact positive.ne' zB
      have bk:0<b y:=lt_of_le_of_ne (c.2.1.mpr positive.le) (Ne.symm bN)
      have bw:read (β y)∈D.physicalSpatialJetWindow:=gb.2.2.2.mpr (by rw [n0];exact bk)
      have gap:=wb.mpr bw
      have closed:Q y=e.symm (β y):=by simp only [Q,not_le.mpr positive,ite_false]
      have ok:=pb gap
      have sep:=D.the_two_original_height_events_over_the_same_selected_positive_gap_lie_on_the_two_distinct_physical_open_faces_of_the_bare_spacetime (read (β y)) bw gap
      rw [closed];refine ⟨memB,(congrArg e.symm eqB).symm ▸ ok.2.1,Or.inr ((congrArg e.symm eqB).symm ▸ sep.2.1.1),?_,?_⟩
      · intro no;exact False.elim (sep.2.1.2 ((congrArg e.symm eqB) ▸ no))
      · intro _;rw [e.right_inv tarB];exact congrArg Prod.fst n0
  · let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
    let Y:=fun w:SpaceModel=>(T.symm w).1
    let X:=fun q:M=>read (e q)
    have src:∀ᶠ q in 𝓝 p,q∈e.source:=(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
    have ec:ContinuousAt e p:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
    have xc:ContinuousAt X p:=(D.frame.symm.continuous.continuousAt.comp (ec.sub continuousAt_const)).snd
    have xZero:X p=0:=by change (D.frame.symm (z-z)).2=0;rw [sub_self,map_zero];rfl
    have xt:Tendsto X (𝓝 p) (𝓝 (0:SpaceModel)):=by simpa only [xZero] using xc.tendsto
    have yt:Tendsto Y (𝓝 (0:SpaceModel)) (𝓝 (0:V)):=by
      have c:Continuous Y:=continuous_fst.comp T.symm.continuous
      have y₀:Y 0=0:=by change (T.symm 0).1=0;rw [map_zero];rfl
      simpa only [y₀] using c.tendsto (0:SpaceModel)
    have ut:Tendsto (fun w:SpaceModel=>(U w).1) (𝓝 0) (𝓝 (0:V)):=by simpa [uz] using reg.self_of_nhds.1.continuousAt.fst.tendsto
    have nt:Tendsto (fun w:SpaceModel=>(N w).1) (𝓝 0) (𝓝 (0:V)):=by simpa [nz] using reg.self_of_nhds.2.1.continuousAt.fst.tendsto
    have sheets:=D.every_true_future_or_past_horizon_point_in_the_same_selected_side_closure_lies_on_its_own_smooth_physical_sheet_event_at_the_written_spatial_coordinate_and_has_nonnegative_original_gap side sr
    have Ylip:=D.the_zero_set_of_its_actual_continued_gap_near_the_selected_corner_is_exactly_its_original_spatial_lip_with_the_very_same_transverse_label
    have gate:=D.the_strict_positive_gap_and_the_true_selected_spatial_window_are_the_same_open_side_in_a_full_neighborhood_of_the_original_corner
    filter_upwards [src,sheets,xt.eventually reg,xt.eventually recon,xt.eventually Ylip,xt.eventually gate,(yt.comp xt).eventually lip,(ut.comp xt).eventually choice,(nt.comp xt).eventually choice] with q source pair values rec tag win ends upper lower
    intro sq cut
    let w:=X q
    obtain ⟨gg,hp,hm⟩:=pair sq
    have zero(g:D.actualContinuationGap w=0):U w=(Y w,0) ∧ N w=(Y w,0):=by
      have li:w=D.spatialActualLip (Y w):=tag.mp g
      exact ⟨(congrArg U li).trans ends.1,(congrArg N li).trans ends.2⟩
    have clocks:0≤(U w).2 ∧ 0≤(N w).2:=by
      rcases eq_or_lt_of_le gg with g|g
      · obtain ⟨h,j⟩:=zero g.symm;rw [h,j];exact ⟨le_rfl,le_rfl⟩
      · have key:=win.mp g;exact ⟨(rec.2.2.1.mp key).le,(rec.2.2.2.mp key).le⟩
    have ua (h:q∈H.HplusClosed):A (U w)=e q ∧ (U w).2=a (U w).1:=by
      have ev:A (U w)=e q:=rec.1.trans (hp.mp h).symm
      have real:e.symm (D.nativeCornerSheetEvent D.upperSpatialContinuation w)=q:=(congrArg e.symm (hp.mp h).symm).trans (e.left_inv source)
      exact ⟨ev,values.2.2.1.mp (real.symm ▸ cut)⟩
    have nb (h:q∈H.HminusClosed):B (N w)=e q ∧ (N w).2=b (N w).1:=by
      have ev:B (N w)=e q:=rec.2.1.trans (hm.mp h).symm
      have real:e.symm (D.nativeCornerSheetEvent D.lowerSpatialContinuation w)=q:=(congrArg e.symm (hm.mp h).symm).trans (e.left_inv source)
      exact ⟨ev,values.2.2.2.mp (real.symm ▸ cut)⟩
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨ev,clock⟩:=ua h
      have g:0≤a (U w).1:=clock ▸ clocks.1
      have s:θ (L (U w).1)≤0:=upper.1.mp g
      have ph:((U w).1,a (U w).1)=U w:=Prod.ext rfl clock.symm
      change Q (U w).1=q
      have hit:Q (U w).1=e.symm (A ((U w).1,a (U w).1)):=ite_eq_left s
      rw [hit,ph,ev,e.left_inv source]
    · intro h
      obtain ⟨ev,clock⟩:=nb h
      have g:0≤b (N w).1:=clock ▸ clocks.2
      have s:0≤θ (L (N w).1):=lower.2.1.mp g
      have ph:((N w).1,b (N w).1)=N w:=Prod.ext rfl clock.symm
      have point:e.symm (B ((N w).1,b (N w).1))=q:=by rw [ph,ev,e.left_inv source]
      change Q (N w).1=q
      by_cases sign:θ (L (N w).1)≤0
      · obtain ⟨_,_,eqA,eqB⟩:=lower.2.2.2 ⟨lower.1.mpr sign,g⟩
        exact (show Q (N w).1=e.symm (A ((N w).1,a (N w).1)) from ite_eq_left sign).trans (eqA.trans (eqB.symm.trans point))
      · exact (show Q (N w).1=e.symm (B ((N w).1,b (N w).1)) from ite_eq_right sign).trans point
    · intro f g
      have native:D.nativeCornerSheetEvent D.upperSpatialContinuation w=D.nativeCornerSheetEvent D.lowerSpatialContinuation w:=(hp.mp f).symm.trans (hm.mp g)
      have height:=congrArg (fun v:SpaceTimeModel=>(D.frame.symm (v-z)).1) native
      change (D.frame.symm ((z+D.frame (D.upperSpatialContinuation w,w))-z)).1=(D.frame.symm ((z+D.frame (D.lowerSpatialContinuation w,w))-z)).1 at height
      simp only [add_sub_cancel_left,D.frame.symm_apply_apply] at height
      obtain ⟨Uf,Nf⟩:=zero (sub_eq_zero.mpr height)
      exact ⟨Uf.trans Nf.symm,congrArg Prod.snd Uf⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_lipschitz_angular_parameter_and_both_reciprocal_germs_of_the_actual_finite_face_own_the_actual_normalized_physical_readers_of_every_point
