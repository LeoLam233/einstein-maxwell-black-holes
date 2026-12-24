import TOD6_OTHER_END_ACTUAL_C30R_THE_LIPSCHITZ_SECTION_AND_RECIPROCAL_ANGLE_GERMS_ARE_REGISTERED_BY_THE_SAME_NORMALIZED_PHYSICAL_FOOT_CHARTS_WHOSE_TRUE_PHASES_OWN_THE_SEPARATED_ORIGINS
import TOD6_OTHER_END_ACTUAL_RECIPROCAL_RELATIVE_SCREEN_GERMS_MAKE_AN_OPEN_HOMEOMORPHISM_IN_WHICH_EVERY_SOURCE_POINT_RETAINS_ITS_TRUE_PHYSICAL_BRANCH_READINGS
import TOD6_OTHER_END_ACTUAL_FINITE_CLOSED_FACE_PASTING_PROVES_RELATIVE_CONTINUITY_OF_THE_PHYSICAL_PIECEWISE_ANGULAR_READER_ON_ONE_OPEN_SELECTED_EDGE_NEIGHBORHOOD_R3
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_open_angle_homeomorphism_of_the_actual_spacelike_cut_owns_both_of_its_true_closed_horizon_foot_charts_and_their_reciprocal_angular_readout_at_every_point_of_either_face
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0)))) (side:Set M)
    (sr:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2)
    (K:Set M) (θ:SpaceTimeModel→ℝ) (center:θ (extChartAt STModel p p)=0) (sm:ContDiffAt ℝ ∞ θ (extChartAt STModel p p))
    (up:0<fderiv ℝ θ (extChartAt STModel p p) (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0))
    (down:fderiv ℝ θ (extChartAt STModel p p) (-D.nativeCornerSheetNullAxis D.lowerSpatialContinuation 0)<0)
    (real:∀ᶠ w in 𝓝 (extChartAt STModel p p),θ w=0↔(extChartAt STModel p).symm w∈K):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p;let _z:=e p
    let E:=K ∩ closure side ∩ (H.HplusClosed ∪ H.HminusClosed)
    ∃(G:D.ActualPhysicalFootChart true side)(P:D.ActualPhysicalFootChart false side)(B:Set V)(C:Set E),IsOpen B ∧ (0:V)∈B ∧ IsOpen C ∧
      (∃w:C,w.val.val=p) ∧ ∃i:B≃ₜC,
        (∀v:B,(i v).val.val∈H.HplusClosed→(G.read (i v).val.val).1=v.val) ∧
        (∀v:B,(i v).val.val∈H.HminusClosed→(P.read (i v).val.val).1=v.val) ∧
        (∀w:C,w.val.val∈H.HplusClosed→(i.symm w).val=(G.read w.val.val).1) ∧
        (∀w:C,w.val.val∈H.HminusClosed→(i.symm w).val=(P.read w.val.val).1):=by
  classical
  intro V e z E
  let X:=fun q:M=>(D.frame.symm (e q-z)).2
  let L:=fun y:V=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
  obtain ⟨A,B,a,b,U,N,G₀,P₀,gr,pr,q0,uz,nz,n0,⟨r,k,rp,lip⟩,reg,src,tgt⟩:=D.the_lipschitz_angular_parameter_and_both_reciprocal_germs_of_the_actual_finite_face_own_the_actual_normalized_physical_readers_of_every_point future side sr K θ center sm up down real
  let J:=fun y:V=>if θ (L y)≤0 then A (y,a y) else B (y,b y)
  let Q:=fun y:V=>if θ (L y)≤0 then e.symm (A (y,a y)) else e.symm (B (y,b y))
  have rep:Q=e.symm ∘ J:=by funext y;by_cases s:θ (L y)≤0 <;> simp [Q,J,s]
  have jc:ContinuousAt J (0:V):=(lip.continuousOn (0:V) (mem_ball_self rp)).continuousAt (ball_mem_nhds _ rp)
  have jt:Tendsto J (𝓝 (0:V)) (𝓝 z):=by
    have eq:J (0:V)=z:=n0
    have h:=jc.tendsto;rw [eq] at h;exact h
  have tm:z∈e.target:=e.map_source (mem_extChartAt_source p)
  have qreg:∀ᶠ y in 𝓝 (0:V),ContinuousAt Q y:=by
    filter_upwards [ball_mem_nhds (0:V) rp,jt.eventually ((isOpen_extChartAt_target p).mem_nhds tm)] with y yb ty
    rw [rep]
    exact ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ty)).comp ((lip.continuousOn y yb).continuousAt (isOpen_ball.mem_nhds yb))
  let f:=fun q:M=>(U (X q)).1
  let g:=fun q:M=>(N (X q)).1
  let read:=fun q:M=>if q∈H.HplusClosed then f q else g q
  have sou:∀ᶠ y in 𝓝 (0:V),ContinuousAt Q y ∧ Q y∈E ∧ read (Q y)=y ∧ (Q y∈H.HplusClosed→f (Q y)=y) ∧ (Q y∈H.HminusClosed→g (Q y)=y):=by
    filter_upwards [qreg,src] with y yc row
    refine ⟨yc,⟨⟨row.1,row.2.1⟩,row.2.2.1⟩,?_,row.2.2.2⟩
    by_cases h:Q y∈H.HplusClosed
    · simp only [read,ite_eq_left h];exact row.2.2.2.1 h
    · simp only [read,ite_eq_right h];exact row.2.2.2.2 (row.2.2.1.resolve_left h)
  have xc:∀ᶠ q in 𝓝 p,ContinuousAt X q:=by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source (I:=STModel) p)] with q sq
    have c:ContinuousAt e q:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds sq)
    exact (D.frame.symm.continuous.continuousAt.comp (c.sub continuousAt_const)).snd
  have x0:X p=0:=by change (D.frame.symm (z-z)).2=0;rw [sub_self,map_zero];rfl
  have xt:Tendsto X (𝓝 p) (𝓝 (0:SpaceModel)):=x0 ▸ xc.self_of_nhds.tendsto
  have fReg:∀ᶠ q in 𝓝 p,ContinuousAt f q ∧ ContinuousAt g q:=by
    filter_upwards [xc,xt.eventually reg] with q xq d
    exact ⟨(d.1.continuousAt.comp xq).fst,(d.2.continuousAt.comp xq).fst⟩
  have cc:∀ᶠ q in 𝓝 p,ContinuousAt f q ∧ ContinuousAt g q ∧ (q∈E→(q∈H.HplusClosed ∨ q∈H.HminusClosed) ∧ (q∈H.HplusClosed→q∈H.HminusClosed→f q=g q)):=by
    filter_upwards [fReg,tgt] with q sm inv
    exact ⟨sm.1,sm.2,fun w=>⟨w.2,fun h k=>congrArg Prod.fst ((inv w.1.2 w.1.1).2.2 h k).1⟩⟩
  have rel:=the_piecewise_true_screen_reader_of_a_two_face_edge_is_continuous_in_the_edge_subspace_on_one_full_local_neighborhood_when_its_readers_agree_only_on_the_actual_selected_double_locus p E H.HplusClosed H.HminusClosed isClosed_frontier isClosed_frontier f g cc
  have tar:∀ᶠ q in 𝓝 (Q 0),∀w:q∈E,ContinuousAt (fun z:E=>read z.val) (⟨q,w⟩:E) ∧ Q (read q)=q:=by
    rw [show Q 0=p from q0];filter_upwards [rel,tgt] with q ce inv
    intro w
    refine ⟨ce w,?_⟩
    by_cases h:q∈H.HplusClosed
    · simp only [read,ite_eq_left h];exact (inv w.1.2 w.1.1).1 h
    · simp only [read,ite_eq_right h];exact (inv w.1.2 w.1.1).2.1 (w.2.resolve_left h)
  let G:=fun y:V=>(Q y∈H.HplusClosed→f (Q y)=y) ∧ (Q y∈H.HminusClosed→g (Q y)=y)
  have good:∀ᶠ y in 𝓝 (0:V),G y:=sou.mono (fun _ h=>h.2.2.2)
  obtain ⟨B₀,C,bo,bp,co,cp,all,i,forward,_⟩:=reciprocal_screen_germs_with_relative_continuity_own_an_open_homeomorphism_whose_entire_source_also_retains_any_specified_original_label_property_valid_on_its_true_germ E (0:V) Q read sou.self_of_nhds.2.2.1 sou.self_of_nhds.2.1 G good (sou.mono (fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩)) tar
  have plus(v:B₀)(active:(i v).val.val∈H.HplusClosed):f (i v).val.val=v.val:=by
    have ev:((i v).val:M)=Q v.val:=forward v
    rw [ev] at active ⊢
    exact (all v.val v.property).1 active
  have minus(v:B₀)(active:(i v).val.val∈H.HminusClosed):g (i v).val.val=v.val:=by
    have ev:((i v).val:M)=Q v.val:=forward v
    rw [ev] at active ⊢
    exact (all v.val v.property).2 active
  refine ⟨G₀,P₀,B₀,C,bo,bp,co,⟨⟨⟨Q 0,sou.self_of_nhds.2.1⟩,cp⟩,q0⟩,i,?_,?_,?_,?_⟩
  · simpa only [gr] using plus
  · simpa only [pr] using minus
  · intro w active
    have h:=plus (i.symm w) (by simpa only [i.apply_symm_apply] using active)
    simpa only [gr,i.apply_symm_apply] using h.symm
  · intro w active
    have h:=minus (i.symm w) (by simpa only [i.apply_symm_apply] using active)
    simpa only [pr,i.apply_symm_apply] using h.symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_open_angle_homeomorphism_of_the_actual_spacelike_cut_owns_both_of_its_true_closed_horizon_foot_charts_and_their_reciprocal_angular_readout_at_every_point_of_either_face
