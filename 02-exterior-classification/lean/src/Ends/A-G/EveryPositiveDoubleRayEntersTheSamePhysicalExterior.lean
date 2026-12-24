import C30RSeatEndsActualDoubleSectionHasOneRadialReading
import C30RSeatEndsTheActualNormalAxesFillAUniformOriginalFace
import C30RSeatEndsTheWholeOriginalQuadrantIsInteriorFromItsRealAxes
import TOD6_OTHER_END_ACTUAL_EVERY_POSITIVE_COMBINATION_OF_THE_TRUE_OUTGOING_FUTURE_AND_PAST_GENERATORS_AT_A_SELECTED_CORNER_STRICTLY_ENTERS_EACH_OF_THE_TWO_INEQUALITIES_OF_THAT_SAME_LABELLED_EXTERIOR_WEDGE
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
private theorem nonnegative_at_the_native_closed_side {X:Type*}[TopologicalSpace X](U:Set X)(p:X)(f:X→ℝ)
    (h:∀ᶠ q in 𝓝 p,ContinuousAt f q ∧ (q∈U→0≤f q)):
    ∀ᶠ q in 𝓝 p,q∈closure U→0≤f q:=by
  filter_upwards [h,eventually_eventually_nhds.mpr h] with q atq nearq
  intro st
  haveI :NeBot (𝓝[U] q):=mem_closure_iff_nhdsWithin_neBot.mp st
  change f q ∈ Ici (0:ℝ)
  apply isClosed_Ici.mem_of_tendsto (atq.1.tendsto.mono_left (show 𝓝[U] q ≤ 𝓝 q from nhdsWithin_le_nhds))
  filter_upwards [nearq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x h u;exact h.2 u

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [MeasurableSpace M][BorelSpace M]

/-- In the original two-normal spacetime exponential of the supplied
separated mark, every point with two strictly positive, sufficiently
small outward affine readings is in THAT marked exterior.  This is
uniform up to either axis of the open quadrant, not only along balanced
rays. The two boundary axes are physical flights on their actual sheets. -/
theorem every_nearby_positive_pair_of_real_outward_affine_readings_enters_the_actual_selected_physical_wedge_in_the_original_two_normal_exponential
    {H:ClassificationInput (M:=M) (S:=S)}{l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l):
    let p:=l.point;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let Q:=A.room.actualAngularLipImmersion
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let E:=ℝ×ℝ×Y
    let J:=fun z:E=>H.actualExpBase (Q z.2.2,chartBackward p (Q z.2.2) (z.1 • k true z.2.2+z.2.1 • k false z.2.2))
    Tendsto J (𝓝 (0:E)) (𝓝 p) ∧ ∀ᶠ z in 𝓝 (0:E),0<z.1→0<z.2.1→J z∈A.side:=by
  classical
  intro p e Y Q k E J
  let D:=A.room;let o:=e p;let frame:=D.frame.symm
  let shift:=fun x:SpaceTimeModel=>frame (x-o)
  let lower:=D.lowerSpatialContinuation;let upper:=D.upperSpatialContinuation
  let gap:=fun (f:SpaceModel→ℝ)(x:SpaceTimeModel)=>(shift x).1-f (shift x).2
  let fm:=gap lower;let fp:=fun x=> -(gap upper x)
  let j:=e∘J
  have Q0:Q 0=p:=((A.foot true).lip.self_of_nhds).symm.trans (A.foot true).flow_zero
  have scaleJ(funw:E):J funw=H.actualExpBase (Q funw.2.2,chartBackward p (Q funw.2.2) (funw.1 • ((1:ℝ) • k true funw.2.2)+funw.2.1 • ((1:ℝ) • k false funw.2.2))):=by simp only [one_smul];rfl
  obtain ⟨bl,smj,rows,inside,_⟩:=A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  let pos:E:=(0,0,(0:Y))
  have J₀:J pos=p:=(scaleJ _).trans (bl.trans Q0)
  have j₀:j pos=o:=congrArg e J₀
  have js:ContDiffAt ℝ ∞ j pos:=by simpa only [j,J,k,Q,e,p,one_smul,pos] using smj
  have row(z:E):fderiv ℝ j pos z=z.1 • k true 0+z.2.1 • k false 0+fderiv ℝ (e∘Q) 0 z.2.2:=by
    simpa only [j,J,k,Q,e,p,one_smul,pos] using rows z
  have sj:Tendsto j (𝓝 pos) (𝓝 o):=j₀ ▸ js.continuousAt.tendsto
  have Jn:Tendsto J (𝓝 pos) (𝓝 p):=by
    have inv:∀ᶠ z in 𝓝 pos,e.symm (j z)=J z:=by
      filter_upwards [inside] with z zz;exact e.left_inv ((scaleJ z).symm ▸ zz.2)
    have st:e p∈e.target:=e.map_source (mem_extChartAt_source p)
    have ec:ContinuousAt e.symm (e p):=(contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds st) |>.continuousAt
    exact (tendsto_congr' inv).mp (show Tendsto (e.symm∘j) (𝓝 pos) (𝓝 p) by simpa only [e.left_inv (mem_extChartAt_source p)] using ec.tendsto.comp sj)
  refine ⟨Jn,?_⟩
  let R:=originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  have r0:R 0∈D.room:=R.map_zero.symm ▸ D.room0
  have ls:ContDiffAt ℝ ∞ lower 0:=((D.jq_smooth.contDiffAt (D.room_open.mem_nhds r0)).comp 0 R.contDiff.contDiffAt).fst
  have us:ContDiffAt ℝ ∞ upper 0:=((D.jp_smooth.contDiffAt (D.room_open.mem_nhds r0)).comp 0 R.contDiff.contDiffAt).fst
  have sz:shift o=0:=by change frame (o-o)=0;rw [sub_self,map_zero]
  have sd:HasFDerivAt shift frame.toContinuousLinearMap o:=by exact frame.hasFDerivAt.comp o ((hasFDerivAt_id o).sub_const o)
  have ss:ContDiffAt ℝ ∞ shift o:=frame.contDiff.contDiffAt.comp o (contDiffAt_id.sub contDiffAt_const)
  have gd(f:SpaceModel→ℝ)(fs:ContDiffAt ℝ ∞ f 0):HasFDerivAt (gap f) (originalCornerAmbientConormal D.frame (fderiv ℝ f 0)) o:=by
    let a:=ContinuousLinearMap.fst ℝ ℝ SpaceModel;let b:=ContinuousLinearMap.snd ℝ ℝ SpaceModel
    have w:(shift o).2=0:=congrArg Prod.snd sz
    have ff:HasFDerivAt f (fderiv ℝ f 0) (shift o).2:=w.symm ▸ (fs.differentiableAt (by simp)).hasFDerivAt
    have h:HasFDerivAt (gap f) ((a.comp frame.toContinuousLinearMap)-(fderiv ℝ f 0).comp (b.comp frame.toContinuousLinearMap)) o:=(a.hasFDerivAt.comp o sd).sub (ff.comp o (b.hasFDerivAt.comp o sd))
    convert h using 1
    ext z;rfl
  have gs(f:SpaceModel→ℝ)(fs:ContDiffAt ℝ ∞ f 0):ContDiffAt ℝ ∞ (gap f) o:=by
    have z:(shift o).2=0:=congrArg Prod.snd sz
    exact ss.fst.sub ((show ContDiffAt ℝ ∞ f (shift o).2 from z.symm ▸ fs).comp o ss.snd)
  have cone:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  let g:=coordTensor H.g p
  let n:=originalCornerAmbientConormal D.frame (fderiv ℝ lower 0)
  let h:=originalCornerAmbientConormal D.frame (fderiv ℝ upper 0)
  let kl:= -chartGradient g n o;let kp:= -chartGradient g h o
  have neg:chartB g o kl kp<0:=(D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection A.orientation).1
  have signed(i:Bool):k i 0=(if i then kp else -kl):=by
    let T:=𝓘(ℝ,Y×ℝ);let f:=(A.foot i).flow
    have src:f 0∈e.source:=by
      change (A.foot i).flow 0∈(extChartAt STModel p).source
      rw [(A.foot i).flow_zero];exact mem_extChartAt_source p
    have ed:ContMDiffAt STModel STModel ∞ e (f 0):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
    have ck:k i 0=chartForward p (f 0) ((A.foot i).trueOutgoingClockColumn):=by
      change fderiv ℝ (e∘f) 0 ((0:Y),1)=_
      rw [←mfderiv_eq_fderiv,mfderiv_comp 0 (ed.mdifferentiableAt (by simp)) ((A.foot i).flow_smooth.self_of_nhds.mdifferentiableAt (by simp))]
      rfl
    let v₀:SpaceTimeModel:=(A.foot i).trueOutgoingClockColumn
    let cf:=fun m:M=>chartForward p m (show SpaceTimeModel from v₀)
    have move:cf (f 0)=cf p:=congrArg cf (A.foot i).flow_zero
    calc
      k i 0=cf (f 0):=ck
      _=cf p:=move
      _=chartForward p p (chartBackward p p (if i then kp else -kl)):=congrArg (fun w:SpaceTimeModel=>chartForward p p w) (A.column i)
      _=_:=chartForward_backward p p (mem_extChartAt_source p) _
  obtain ⟨_,_,_,_,_,_,nr,ur⟩:=cone
  have pc:0<n (k true 0):=by rw [signed];change 0<n kp;rw [show n kp= -chartB g o kl kp from nr kp];exact neg_pos.mpr neg
  have nc:h (k false 0)<0:=by
    rw [signed];change h (-kl)<0;rw [map_neg]
    have s: -h kl=chartB g o kp kl:=ur kl
    rw [s,chartB_symm H.g H.lorentz p o kp kl];exact neg
  let v:E:=(1,0,0);let w:E:=(0,1,0)
  have jv:fderiv ℝ j pos v=k true 0:=by rw [row];simp [v]
  have jw:fderiv ℝ j pos w=k false 0:=by rw [row];simp [w]
  let L:=fm∘j;let U:=fp∘j
  have fr:HasFDerivAt L (n.comp (fderiv ℝ j pos)) pos:=((show HasFDerivAt fm n (j pos) from j₀.symm ▸ gd lower ls).comp pos (js.differentiableAt (by simp)).hasFDerivAt)
  have gr:HasFDerivAt U ((-h).comp (fderiv ℝ j pos)) pos:=((show HasFDerivAt fp (-h) (j pos) from j₀.symm ▸ (gd upper us).neg).comp pos (js.differentiableAt (by simp)).hasFDerivAt)
  have lpos:0<fderiv ℝ L pos v:=by rw [fr.fderiv,ContinuousLinearMap.comp_apply,jv];exact pc
  have upos:0<fderiv ℝ U pos w:=by rw [gr.fderiv,ContinuousLinearMap.comp_apply,jw,neg_apply];exact neg_pos.mpr nc
  have fmS:ContDiffAt ℝ 1 fm o:=(gs lower ls).of_le (by simp)
  have fpS:ContDiffAt ℝ 1 fp o:=(gs upper us).neg.of_le (by simp)
  have lch:ContDiffAt ℝ 1 L pos:=(show ContDiffAt ℝ 1 fm (j pos) from j₀.symm ▸ fmS).comp pos (js.of_le (by simp))
  have uch:ContDiffAt ℝ 1 U pos:=(show ContDiffAt ℝ 1 fp (j pos) from j₀.symm ▸ fpS).comp pos (js.of_le (by simp))
  have lcont:ContinuousAt (fun z=>fderiv ℝ L z v) pos:=(lch.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have ucont:ContinuousAt (fun z=>fderiv ℝ U z w) pos:=(uch.fderiv_right (m:=0) (by simp)).continuousAt.clm_apply continuousAt_const
  have prices:∀ᶠ z in 𝓝 pos,DifferentiableAt ℝ L z ∧ DifferentiableAt ℝ U z ∧ 0<fderiv ℝ L z v ∧ 0<fderiv ℝ U z w:=by
    filter_upwards [lch.eventually (by simp),uch.eventually (by simp),lcont.eventually (Ioi_mem_nhds lpos),ucont.eventually (Ioi_mem_nhds upos)] with z a b c d
    exact ⟨a.differentiableAt (by simp),b.differentiableAt (by simp),c,d⟩
  have econt:ContinuousAt e p:=(contMDiffAt_extChartAt' (I:=STModel) (n:=∞) (mem_chart_source SpaceTimeModel p)).continuousAt
  have closed(f:SpaceTimeModel→ℝ)(fs:ContDiffAt ℝ 1 f o)(qtest:∀ᶠ q in 𝓝 p,q∈A.side→0<f (e q)):
      ∀ᶠ q in 𝓝 p,q∈closure A.side→0≤f (e q):=by
    apply nonnegative_at_the_native_closed_side
    filter_upwards [econt.tendsto.eventually (fs.eventually (by simp)),(isOpen_extChartAt_source (I:=STModel) p).mem_nhds (mem_extChartAt_source (I:=STModel) p),qtest] with q sc here posq
    exact ⟨sc.continuousAt.comp (f:=e) ((contMDiffAt_extChartAt' (I:=STModel) (n:=∞) (by simpa only [e,extChartAt_source] using here)).continuousAt),fun h=>(posq h).le⟩
  have lclosed:=closed fm fmS (A.sideRead.mono (fun q h inside=>sub_pos.mpr (h.mp inside).1))
  have uclosed:=closed fp fpS (A.sideRead.mono (fun q h inside=>neg_pos.mpr (sub_neg.mpr (h.mp inside).2)))
  let X:=ℝ×Y
  let ins:=fun i:Bool=>fun t:X=>if i then ((t.1,0,t.2):E) else (0,t.1,t.2)
  have cv(i:Bool):Tendsto (ins i) (𝓝 0) (𝓝 pos):=by
    cases i
    · exact (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).tendsto 0
    · exact (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto 0
  have fx(i:Bool):∀ᶠ t:X in 𝓝 0,0<t.1→J (ins i t)∈closure A.side:=by
    obtain ⟨d,dp,a,ap,real⟩:=(A.foot i).the_actual_physical_outgoing_corner_foot_has_a_common_positive_affine_radius_on_all_nearby_angles_for_its_own_exponential_together_with_its_own_native_half_face
    have radius:∀ᶠ t:X in 𝓝 0,‖t.2‖<d:=(continuous_snd.tendsto (0:X)).eventually (ball_mem_nhds (0:Y) dp) |>.mono (fun t h=>mem_ball_zero_iff.mp h)
    have time:∀ᶠ t:X in 𝓝 0,t.1<a:=(continuous_fst.tendsto (0:X)).eventually (Iio_mem_nhds ap)
    filter_upwards [radius,time] with t r ti
    intro tp
    obtain ⟨u,_,face,eq⟩:=real t.2 r t.1 ⟨tp,ti⟩
    have hit:=eq.symm ▸ face.1
    cases i <;> simpa only [ins,J,k,Q,e,ite_false,ite_true,Bool.false_eq_true,zero_smul,add_zero,zero_add,Prod.snd,Prod.fst] using hit
  have axes:∀ᶠ t:X in 𝓝 0,0<t.1→0≤L (0,t.1,t.2) ∧ 0≤U (t.1,0,t.2):=by
    filter_upwards [fx false,fx true,(Jn.comp (cv false)).eventually lclosed,(Jn.comp (cv true)).eventually uclosed] with t lb ub rl ru
    exact fun tp=>⟨rl (lb tp),ru (ub tp)⟩
  have entry:=opposite_transverse_prices_and_closed_original_axes_put_the_entire_nearby_open_positive_quadrant_in_both_true_strict_sides L U prices axes
  filter_upwards [entry,Jn.eventually A.sideRead] with z cb real
  intro ap bp
  have h:=cb ap bp
  exact real.mpr ⟨sub_pos.mp h.1,sub_neg.mp (neg_pos.mp h.2)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_nearby_positive_pair_of_real_outward_affine_readings_enters_the_actual_selected_physical_wedge_in_the_original_two_normal_exponential
