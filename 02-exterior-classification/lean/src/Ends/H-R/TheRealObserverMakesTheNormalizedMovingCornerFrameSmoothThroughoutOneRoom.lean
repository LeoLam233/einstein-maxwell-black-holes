import C30RSeatEndsRindlerTrace
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The physical observer and the real two null columns produce smooth gauges on a
whole native angular neighbourhood. They read back the unreplaced physical vectors
at every angle, including the second leg fixed by the true half-pair. -/
theorem in_an_actual_original_double_end_room_the_same_spacetime_observer_writes_both_normalized_null_legs_as_smooth_positive_multiples_of_its_true_foot_columns
    {H:ClassificationInput (M:=M) (S:=S)}{l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l)
    (W:(x:M)→TVec x)(Ws:∀p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime W p) z)
    (seen:H.g l.point (W l.point) (A.phase true).2<0):
    let p:=l.point;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let I:=𝓘(ℝ,Y×ℝ);let Q:=A.room.actualAngularLipImmersion;let j:=e∘Q
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let col:Bool→Y→SpaceTimeModel:=fun i y=>mfderiv I STModel (A.foot i).flow (y,0) ((0,1):Y×ℝ)
    let g:=chartB (coordTensor H.g p)
    let a:=fun y=>(-g (j y) (writtenTime W p (j y)) (k true y))⁻¹
    let b:=fun y=>(2*g (j y) (a y • k true y) (k false y))⁻¹
    ∀ᶠ y:Y in 𝓝 0, Q y∈e.source ∧
      (∀i,k i y=chartForward p (Q y) (col i y)) ∧
      0<a y ∧ 0<b y ∧ ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ b y ∧
      ContDiffAt ℝ ∞ (fun x=>a x • k true x) y ∧ ContDiffAt ℝ ∞ (fun x=>b x • k false x) y ∧
      a y=(-H.g (Q y) (W (Q y)) (col true y))⁻¹ ∧
      b y=(2*H.g (Q y) (a y • col true y) (col false y))⁻¹ ∧
      g (j y) (a y • k true y) (b y • k false y)=1/2:=by
  classical
  intro p e Y I Q j k col g a b
  let v:Y→L[ℝ]Y×ℝ:=ContinuousLinearMap.inl ℝ Y ℝ
  have vt:Tendsto v (𝓝 0) (𝓝 0):=v.map_zero ▸ v.continuous.tendsto 0
  have frame:=A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood
  have link(i:Bool):∀ᶠ y:Y in 𝓝 0,k i y=chartForward p (Q y) (col i y):=by
    let F:=A.foot i
    filter_upwards [frame,F.lip,vt.eventually F.flow_smooth] with y fr lp sm
    have loc:F.flow (y,0)=Q y:=lp
    have hit:F.flow (y,0)∈e.source:=loc.symm ▸ fr.1
    have es:ContMDiffAt STModel STModel ∞ e (F.flow (y,0)):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hit)
    have eq:=mfderiv_comp_apply (y,(0:ℝ)) (es.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp)) ((0,1):Y×ℝ)
    rw [mfderiv_eq_fderiv] at eq
    change k i y=chartForward p (F.flow (y,0)) (col i y) at eq
    rwa [loc] at eq
  let n:=fun y=>-g (j y) (writtenTime W p (j y)) (k true y)
  have phys:∀ᶠ y:Y in 𝓝 0,n y= -H.g (Q y) (W (Q y)) (col true y):=by
    filter_upwards [frame,link true] with y fr leg
    have wt:writtenTime W p (j y)=chartForward p (Q y) (W (Q y)):=by
      change chartForward p (e.symm (e (Q y))) (W (e.symm (e (Q y))))=_
      rw [e.left_inv fr.1]
    change -chartB (coordTensor H.g p) (e (Q y)) (writtenTime W p (j y)) (k true y)=_
    rw [chartB_read_at_source H.g p (Q y) fr.1,wt,leg,chartBackward_forward p (Q y) fr.1 (W (Q y))]
    exact congrArg (fun v:SpaceTimeModel=> -H.g (Q y) (W (Q y)) v) (chartBackward_forward p (Q y) fr.1 (col true y))
  have nreg:∀ᶠ y:Y in 𝓝 0,ContDiffAt ℝ ∞ n y:=by
    filter_upwards [frame] with y fr
    have gs:ContDiffAt ℝ ∞ (fun z=>g (j z)) y:=((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source fr.1))).comp (f:=j) y fr.2.1
    exact ((gs.clm_apply ((Ws p _ (e.map_source fr.1)).comp (f:=j) y fr.2.1)).clm_apply (fr.2.2.1 true).1).neg
  have center:Q 0=p:=((A.foot true).lip.self_of_nhds).symm.trans (A.foot true).flow_zero
  have st:0<n 0:=by
    rw [phys.self_of_nhds,center]
    exact neg_pos.mpr seen
  have positive:∀ᶠ y:Y in 𝓝 0,0<n y:=nreg.self_of_nhds.continuousAt.eventually (Ioi_mem_nhds st)
  filter_upwards [frame,link true,link false,positive,phys,nreg] with y fr kt kn np read ns
  have sa:ContDiffAt ℝ ∞ a y:=ns.inv np.ne'
  have ap:0<a y:=inv_pos.mpr np
  have gs:ContDiffAt ℝ ∞ (fun z=>g (j z)) y:=((actualChartB_smooth H.g H.g_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source fr.1))).comp (f:=j) y fr.2.1
  have sk:=sa.smul (fr.2.2.1 true).1
  let m:=fun z=>2*g (j z) (a z • k true z) (k false z)
  have ms:ContDiffAt ℝ ∞ m y:=contDiffAt_const.mul ((gs.clm_apply sk).clm_apply (fr.2.2.1 false).1)
  have ep:0<g (j y) (a y • k true y) (k false y):=by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_pos ap fr.2.2.2.1
  have mp:0<m y:=mul_pos (by norm_num) ep
  have sb:ContDiffAt ℝ ∞ b y:=ms.inv mp.ne'
  refine ⟨fr.1,fun i=>by cases i <;> assumption,ap,inv_pos.mpr mp,sa,sb,sk,sb.smul (fr.2.2.1 false).1,congrArg (fun x:ℝ=>x⁻¹) read,?_,?_⟩
  · change (2*chartB (coordTensor H.g p) (e (Q y)) _ _)⁻¹=_
    rw [chartB_read_at_source H.g p (Q y) fr.1,kt,kn,map_smul]
    exact congrArg₂ (fun v w:SpaceTimeModel=>(2*H.g (Q y) (a y • v) w)⁻¹) (chartBackward_forward p (Q y) fr.1 (col true y)) (chartBackward_forward p (Q y) fr.1 (col false y))
  · have eq:g (j y) (a y • k true y) (b y • k false y)=b y*g (j y) (a y • k true y) (k false y):=by rw [map_smul,smul_eq_mul]
    rw [eq]
    change (2*_)⁻¹*_=1/2
    field_simp [ep.ne'] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.in_an_actual_original_double_end_room_the_same_spacetime_observer_writes_both_normalized_null_legs_as_smooth_positive_multiples_of_its_true_foot_columns