import TOD6_OTHER_END_ACTUAL_C30R_THE_WRITTEN_IMMERSION_OF_EACH_ACTUAL_PHYSICAL_CORNER_FOOT_CHART_HAS_RANK_THREE_ON_A_FULL_OPEN_ROOM_AND_NULL_CLOCK_PAIRINGS_ON_ITS_REAL_CLOSED_HALF_R2
import TOD6_OTHER_END_ACTUAL_C30R_TWO_ACTUAL_REGISTERED_MOVING_CORNER_MARKS_OWN_THE_NORMALIZED_POSITIVE_HALF_PAIR_AND_RECIPROCAL_TRUE_STATIONARY_TRANSPORT_FOR_ANY_POSITIVE_OUTGOING_GAUGES_R3
import GEODESIC_ACTUAL_CHART_CONE_R2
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

namespace ClassificationInput.ActualDoubleAxisMark
variable [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
/-- This four-dimensional frame is *produced* by the same two actual registered
foot charts of a separated corner. Its normal legs are their own unrescaled
affine-direction columns, and its two screen legs are the differential of the
common physical lip in the very same receiving chart. -/
theorem both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)} (A:H.ActualDoubleAxisMark l):
    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis
    let E:=Y×ℝ;let J:=e∘A.room.actualAngularLipImmersion
    let j:=fun b:Bool=>e∘(A.foot b).flow
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (j b) (y,0) ((0,1):E)
    let h:=chartB (coordTensor H.g p)
    let ti:=writtenTime H.timeDirection p
    ∀ᶠ y:Y in 𝓝 0,let d:=fderiv ℝ J y
      let L:(ℝ×ℝ×Y)→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)).smulRight (k true y)
        +((ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))).smulRight (k false y)
        +d.comp ((ContinuousLinearMap.snd ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)))
      A.room.actualAngularLipImmersion y∈e.source ∧ ContDiffAt ℝ ∞ J y ∧
      (∀b,ContDiffAt ℝ ∞ (k b) y ∧ h (J y) (k b y) (k b y)=0 ∧ ∀u:Y,h (J y) (d u) (k b y)=0) ∧
      0<h (J y) (k true y) (k false y) ∧ h (J y) (k true y) (ti (J y))<0 ∧
      0<h (J y) (k false y) (ti (J y)) ∧ Bijective L:=by
  classical
  intro p e Y E J j k h ti
  let v:Y→L[ℝ]E:=ContinuousLinearMap.inl ℝ Y ℝ
  let W:E:=(0,1)
  have v0:v 0=0:=map_zero _
  have vT:Tendsto v (𝓝 0) (𝓝 (0:E)):=v0 ▸ v.continuous.tendsto 0
  have single(b:Bool):∀ᶠ y:Y in 𝓝 0,
      A.room.actualAngularLipImmersion y∈e.source ∧ ContDiffAt ℝ ∞ J y ∧ ContDiffAt ℝ ∞ (k b) y ∧
      h (J y) (k b y) (k b y)=0 ∧ (∀u:Y,h (J y) (fderiv ℝ J y u) (k b y)=0) ∧ Injective (fderiv ℝ J y):=by
    let B:=A.foot b
    have same:J=ᶠ[𝓝 (0:Y)] j b ∘ v:=B.lip.mono (fun y hy=>(congrArg e hy).symm)
    have rank:=B.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
    filter_upwards [vT.eventually rank,B.lip,eventually_eventually_nhds.mpr same] with y hy lip loc
    have leq : J =ᶠ[𝓝 y] j b ∘ v := loc
    obtain ⟨phys,js,ji,gram⟩:=hy
    have w0:(v y).2=0:=rfl
    have value:J y=j b (v y):=leq.self_of_nhds
    have sj:ContDiffAt ℝ ∞ J y:=(js.comp y v.contDiff.contDiffAt).congr_of_eventuallyEq leq
    have sjac:fderiv ℝ J y=(fderiv ℝ (j b) (v y)).comp v:=by
      rw [leq.fderiv_eq,fderiv_comp y (js.differentiableAt (by simp)) v.differentiableAt,v.hasFDerivAt.fderiv]
    have cols:ContDiffAt ℝ ∞ (fun z:E=>fderiv ℝ (j b) z W) (v y):=
      (js.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have ss:A.room.actualAngularLipImmersion y∈e.source:=lip ▸ phys
    have gw:=gram (by rw [w0])
    have right(u:E):h (J y) (fderiv ℝ (j b) (v y) u) (k b y)=0:=by
      rw [value]
      exact gw u
    have inj:Injective (fderiv ℝ J y):=by
      intro u w eq
      rw [sjac] at eq
      exact congrArg Prod.fst (ji eq)
    refine ⟨ss,sj,cols.comp y v.contDiff.contDiffAt,right W,?_,inj⟩
    intro u
    rw [sjac]
    exact right (v u)
  have initH:=A.room.the_two_selected_native_outgoing_corner_axes_are_physically_future_and_past_null_for_the_actual_original_time_direction_and_have_strictly_positive_cross_pairing A.orientation
  have ps:p∈e.source:=mem_extChartAt_source p
  have j0:J 0=e p:=by
    change e (A.room.actualAngularLipImmersion 0)=e p
    have eq:=((A.foot true).lip.self_of_nhds).symm.trans (A.foot true).flow_zero
    rw [eq]
  have at0(b:Bool):chartBackward p p (k b 0)=(A.foot b).trueOutgoingClockColumn:=by
    let B:=A.foot b
    have fs:=B.flow_smooth.self_of_nhds
    have val:B.flow (0:E)=p:=B.flow_zero
    have es:B.flow (0:E)∈e.source:=val.symm ▸ ps
    have ed:ContMDiffAt STModel STModel ∞ e (B.flow (0:E)):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using es)
    have dk:k b 0=chartForward p (B.flow 0) B.trueOutgoingClockColumn:=by
      change fderiv ℝ (e ∘ B.flow) (0:E) W=_
      rw [←mfderiv_eq_fderiv,mfderiv_comp 0 (ed.mdifferentiableAt (by simp)) (fs.mdifferentiableAt (by simp))]
      rfl
    rw [val] at dk
    exact (congrArg (chartBackward p p) dk).trans (chartBackward_forward p p ps (show TVec p from B.trueOutgoingClockColumn))
  have init:0<h (J 0) (k true 0) (k false 0) ∧ h (J 0) (k true 0) (ti (J 0))<0 ∧ 0<h (J 0) (k false 0) (ti (J 0)):=by
    have time:chartBackward p p (ti (e p))=H.timeDirection p:=by
      change chartBackward p p (chartForward p (e.symm (e p)) (H.timeDirection (e.symm (e p))))=_
      rw [e.left_inv ps,chartBackward_forward p p ps]
    have physical(v w:SpaceTimeModel):h (e p) v w=H.g p (chartBackward p p v) (chartBackward p p w):=
      chartB_read_at_source H.g p p ps v w
    rw [j0]
    simp only [physical,at0,time]
    change 0<H.g l.point (A.foot true).trueOutgoingClockColumn (A.foot false).trueOutgoingClockColumn ∧
      H.g l.point (A.foot true).trueOutgoingClockColumn (H.timeDirection l.point)<0 ∧
      0<H.g l.point (A.foot false).trueOutgoingClockColumn (H.timeDirection l.point)
    rw [A.column true,A.column false]
    refine ⟨?_,?_,?_⟩
    · simpa only [ite_true,Bool.false_eq_true,ite_false,neg_neg] using initH.2.2.2.2
    · simpa only [ite_true,neg_neg] using initH.2.2.1.2
    · have neg:=initH.2.2.2.1.2
      simpa only [Bool.false_eq_true,ite_false,map_neg,neg_apply,neg_lt_zero,neg_neg] using neg
  have js:ContinuousAt J 0:=(single true).self_of_nhds.2.1.continuousAt
  have co(b:Bool):ContinuousAt (k b) 0:=(single b).self_of_nhds.2.2.1.continuousAt
  have bt: J 0∈e.target:=j0.symm ▸ e.map_source ps
  have bc:ContinuousAt (fun y=>h (J y)) 0:=((actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt
    ((isOpen_extChartAt_target p).mem_nhds bt)).comp (f:=J) js
  have tc:ContinuousAt (fun y=>ti (J y)) 0:=((H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds bt)).comp (f:=J) js
  have pc:=((bc.clm_apply (co true)).clm_apply (co false)).eventually (Ioi_mem_nhds init.1)
  have qc:=((bc.clm_apply (co true)).clm_apply tc).eventually (Iio_mem_nhds init.2.1)
  have nc:=((bc.clm_apply (co false)).clm_apply tc).eventually (Ioi_mem_nhds init.2.2)
  filter_upwards [single true,single false,pc,qc,nc] with y ka na pair plus minus
  dsimp only
  let d:=fderiv ℝ J y
  let K:=k true y;let N:=k false y;let G:=h (J y)
  let L:(ℝ×ℝ×Y)→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)).smulRight K
      +((ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))).smulRight N
      +d.comp ((ContinuousLinearMap.snd ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)))
  have data(b:Bool):ContDiffAt ℝ ∞ (k b) y ∧ G (k b y) (k b y)=0 ∧ ∀u:Y,G (d u) (k b y)=0:=by
    cases b
    · exact ⟨na.2.2.1,na.2.2.2.1,na.2.2.2.2.1⟩
    · exact ⟨ka.2.2.1,ka.2.2.2.1,ka.2.2.2.2.1⟩
  have nk:G N K=G K N:=chartB_symm H.g H.lorentz p (J y) N K
  have pair' :G K N≠0:=ne_of_gt pair
  have same:Injective L:=by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨a,b,vv⟩ hz
    change a • K+b • N+d vv=0 at hz
    have x:=congrArg (fun w:SpaceTimeModel=>G w K) hz
    have z:=congrArg (fun w:SpaceTimeModel=>G w N) hz
    have kk:G K K=0:=(data true).2.1
    have nn:G N N=0:=(data false).2.1
    have vk:G (d vv) K=0:=(data true).2.2 vv
    have vn:G (d vv) N=0:=(data false).2.2 vv
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,map_zero,zero_apply,kk,nn,vk,vn,nk,mul_zero,add_zero,zero_add] at x z
    have ha:a=0:=(mul_eq_zero.mp z).resolve_right pair'
    have hb:b=0:=(mul_eq_zero.mp x).resolve_right pair'
    have hd:d vv=0:=by rw [ha,hb,zero_smul,zero_smul,add_zero,zero_add] at hz;exact hz
    have hv:vv=0:=ka.2.2.2.2.2 (hd.trans d.map_zero.symm)
    exact Prod.ext ha (Prod.ext hb hv)
  have dim:Module.finrank ℝ (ℝ×ℝ×Y)=Module.finrank ℝ SpaceTimeModel:=by
    change Module.finrank ℝ (ℝ×ℝ×OriginalCornerTransversePlane A.room.axis)=_
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,
      original_corner_true_transverse_plane_finrank A.room.axis A.room.unit_axis,finrank_euclideanSpace_fin]
  exact ⟨ka.1,ka.2.1,data,pair,plus,minus,same,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp same⟩
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood
