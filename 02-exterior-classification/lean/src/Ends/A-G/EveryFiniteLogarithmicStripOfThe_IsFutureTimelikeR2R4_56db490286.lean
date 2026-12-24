import C30RSeatEndsEveryPositiveDoubleRayEntersTheSamePhysicalExterior
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_SEPARATED_CORNER_LABEL_HAS_THE_FULL_SMOOTH_TWO_NORMAL_EXPONENTIAL_GERM_OF_ITS_OWN_TWO_FOOT_FIELDS_WITH_A_REAL_INVERSE_FOR_BOTH_SIGNED_AXES_AND_ALL_ANGULAR_COORDINATES_R7
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem around_a_compact_log_interval {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    (I:Set X)(kc:IsCompact I)(y:Y)(C:X×Y→Prop)
    (n:∀x∈I,∀ᶠ z:X×Y in 𝓝 (x,y),C z):∀ᶠ t:Y in 𝓝 y,∀x∈I,C (x,t):=by
  let A: Set (X×Y):={z|C z}
  have sub:I×ˢ({y}:Set Y)⊆interior A:=by
    rintro ⟨x,y'⟩ ⟨xi,yy⟩
    have eq:y'=y:=yy
    rw [eq];exact mem_interior_iff_mem_nhds.mpr (n x xi)
  obtain ⟨U,V,_,vo,cover,vy,all⟩:=generalized_tube_lemma kc (isCompact_singleton (x:=y)) isOpen_interior sub
  filter_upwards [vo.eventually_mem (vy (mem_singleton y))] with t ht
  intro x hx;exact interior_subset (all ⟨cover hx,ht⟩)

/-- A bounded interval of logarithmic times, including both ends, stays
simultaneously in the original open exterior on one positive radial/angle
neighbourhood of the true origin. The derivative is the real derivative of
the written normal exponential at THAT time, pulled back to the physical
tangent space. It is future timelike throughout. A compact interval is used
rather than assuming a uniform estimate over unbounded boost speeds. -/
theorem each_finite_logarithmic_time_strip_of_the_true_signed_exponential_of_a_native_double_mark_has_one_common_positive_radial_angular_neighbourhood_and_a_real_future_timelike_clock_at_every_time
    {H:ClassificationInput (M:=M) (S:=S)}{l:ActualS1OriginalLabel H}(A:H.ActualDoubleAxisMark l)
    (a b:OriginalCornerTransversePlane A.room.axis→ℝ)(ac:ContinuousAt a 0)(bc:ContinuousAt b 0)(ap:0<a 0)(bp:0<b 0)
    (B:Set ℝ)(compact:IsCompact B):
    let p:=l.point;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let E:=ℝ×ℝ×Y;let Q:=A.room.actualAngularLipImmersion
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let J:=fun z:E=>H.actualExpBase (Q z.2.2,chartBackward p (Q z.2.2) (z.1 • k true z.2.2+z.2.1 • k false z.2.2));let f:=e∘J
    let Z:=fun t:ℝ=>fun x:ℝ×Y=>(x.1*(a x.2*Real.exp t),x.1*(b x.2*Real.exp (-t)),x.2)
    let D:=fun t:ℝ=>fun y:Y=>(a y*Real.exp t,-(b y*Real.exp (-t)),(0:Y))
    ∀ᶠ x:ℝ×Y in 𝓝 0,∀t∈B,0<x.1→
      let w:=Z t x;let v:=x.1 • fderiv ℝ f w (D t x.2)
      J w∈A.side ∧ J w∈e.source ∧ HasDerivAt (fun s:ℝ=>f (Z s x)) v t ∧
         FutureTimelike H.g H.timeDirection (J w) (chartBackward p (J w) v):=by
  classical
  intro p e Y E Q k J f Z D
  let g:=chartB (coordTensor H.g p);let ti:=writtenTime H.timeDirection p
  let z0:E:=(0,0,0)
  obtain ⟨raw₀,rawS,rawD,rawWin,_⟩:=A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds (fun _=>1) (fun _=>1) contDiffAt_const contDiffAt_const zero_lt_one zero_lt_one
  have j0:J z0=p:=by
    have q0:Q 0=p:=((A.foot true).lip.self_of_nhds).symm.trans (A.foot true).flow_zero
    change H.actualExpBase (Q 0,chartBackward p (Q 0) ((0:ℝ) • k true 0+(0:ℝ) • k false 0))=p
    rw [zero_smul,zero_smul,add_zero,map_zero];exact (congrArg Prod.fst (H.actualExpPhase_zero_launch _)).trans q0
  have f0:f z0=e p:=congrArg e j0
  have fs:ContDiffAt ℝ ∞ f z0:=by simpa only [f,J,k,Q,e,p,z0,one_smul] using rawS
  have row(v:E):fderiv ℝ f z0 v=v.1 • k true 0+v.2.1 • k false 0+fderiv ℝ (e∘Q) 0 v.2.2:=by
    simpa only [f,J,k,Q,e,p,z0,one_smul] using rawD v
  have source:∀ᶠ z:E in 𝓝 z0,J z∈e.source:=by
    filter_upwards [rawWin] with z h
    simpa only [J,k,Q,e,p,one_smul] using h.2
  have openW:=every_nearby_positive_pair_of_real_outward_affine_readings_enters_the_actual_selected_physical_wedge_in_the_original_two_normal_exponential A
  have fr:=A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood.self_of_nhds
  have epi:e p∈e.target:=e.map_source (mem_extChartAt_source p)
  have gr:ContinuousAt g (f z0):=by rw [f0];exact (actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt ((isOpen_extChartAt_target p).mem_nhds epi)
  have tr:ContinuousAt ti (f z0):=by rw [f0];exact (H.direction_continuous p).continuousAt ((isOpen_extChartAt_target p).mem_nhds epi)
  have q0:Q 0=p:=((A.foot true).lip.self_of_nhds).symm.trans (A.foot true).flow_zero
  have base:f z0=(e∘Q) 0:=f0.trans (congrArg e q0).symm
  have phys(x:M)(hx:x∈e.source):chartBackward p x (ti (e x))=H.timeDirection x:=by
    change chartBackward p x (chartForward p (e.symm (e x)) (H.timeDirection (e.symm (e x))))=_
    rw [e.left_inv hx,chartBackward_forward p x hx]
  let Strip:=fun z:ℝ×(ℝ×Y)=>0<z.2.1→
    let w:=Z z.1 z.2;let v:=z.2.1 • fderiv ℝ f w (D z.1 z.2.2)
    J w∈A.side ∧ J w∈e.source ∧ HasDerivAt (fun s:ℝ=>f (Z s z.2)) v z.1 ∧
      FutureTimelike H.g H.timeDirection (J w) (chartBackward p (J w) v)
  change ∀ᶠ x:ℝ×Y in 𝓝 0,∀t∈B,Strip (t,x)
  refine around_a_compact_log_interval B compact (0:ℝ×Y) Strip ?_
  intro t _
  let V:=ℝ×(ℝ×Y);let atPnt:V:=(t,0)
  let uv:=fun z:V=>Z z.1 z.2
  let dv:=fun z:V=>D z.1 z.2.2
  let vc:=fun z:V=>fderiv ℝ f (uv z) (dv z)
  have atz:uv atPnt=z0:=by simp [uv,atPnt,Z,z0]
  have yc:ContinuousAt (fun z:V=>z.2.2) atPnt:=(continuous_snd.comp continuous_snd).continuousAt
  have aa:ContinuousAt (fun z:V=>a z.2.2) atPnt:=ContinuousAt.comp (f:=fun z:V=>z.2.2) (g:=a) ac yc
  have bb:ContinuousAt (fun z:V=>b z.2.2) atPnt:=ContinuousAt.comp (f:=fun z:V=>z.2.2) (g:=b) bc yc
  have uc:ContinuousAt uv atPnt:=by dsimp only [uv,Z];fun_prop
  have dc:ContinuousAt dv atPnt:=by dsimp only [dv,D];fun_prop
  have ut:Tendsto uv (𝓝 atPnt) (𝓝 z0):=atz ▸ uc.tendsto
  have fc:ContinuousAt (fun z=>f (uv z)) atPnt:=(show ContinuousAt f (uv atPnt) from atz.symm ▸ fs.continuousAt).comp uc
  have uc':ContinuousAt vc atPnt:=((show ContinuousAt (fderiv ℝ f) (uv atPnt) from atz.symm ▸ (fs.fderiv_right (m:=1) (by simp)).continuousAt).comp uc).clm_apply dc
  let A₀:=a 0*Real.exp t;let B₀:=b 0*Real.exp (-t)
  have gp:0<A₀:=mul_pos ap (Real.exp_pos _)
  have gm:0<B₀:=mul_pos bp (Real.exp_pos _)
  let h:=g (f z0);let k₀:=k true 0;let n₀:=k false 0
  have kk:h k₀ k₀=0:=by change g (f z0) _ _=0;rw [base];exact (fr.2.2.1 true).2.1
  have nn:h n₀ n₀=0:=by change g (f z0) _ _=0;rw [base];exact (fr.2.2.1 false).2.1
  have kn:0<h k₀ n₀:=by change 0<g (f z0) _ _;rw [base];exact fr.2.2.2.1
  have nk:h n₀ k₀=h k₀ n₀:=chartB_symm H.g H.lorentz p _ _ _
  have kt:h k₀ (ti (f z0))<0:=by change g (f z0) _ (ti (f z0))<0;rw [base];exact fr.2.2.2.2.1
  have nt:0<h n₀ (ti (f z0)):=by change 0<g (f z0) _ (ti (f z0));rw [base];exact fr.2.2.2.2.2.1
  have vc0:vc atPnt=A₀ • k₀+(-B₀) • n₀:=by
    change fderiv ℝ f (uv atPnt) (A₀,-B₀,(0:Y))=_
    rw [atz,row];simp only [map_zero,add_zero,k₀,n₀]
  have costs: g (f (uv atPnt)) (vc atPnt) (vc atPnt)<0 ∧ g (f (uv atPnt)) (vc atPnt) (ti (f (uv atPnt)))<0:=by
    rw [atz,vc0]
    change h _ _<0 ∧ h _ _<0
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,kk,nn,nk]
    constructor
    · nlinarith only [mul_pos (mul_pos gp gm) kn]
    · nlinarith only [mul_neg_of_pos_of_neg gp kt,mul_pos gm nt]
  have gg:ContinuousAt (fun z=>g (f (uv z))) atPnt:=(show ContinuousAt g (f (uv atPnt)) by rw [atz];exact gr).comp (f:=fun z:V=>f (uv z)) fc
  have tt:ContinuousAt (fun z=>ti (f (uv z))) atPnt:=(show ContinuousAt ti (f (uv atPnt)) by rw [atz];exact tr).comp (f:=fun z:V=>f (uv z)) fc
  have qs:=((gg.clm_apply uc').clm_apply uc').eventually (Iio_mem_nhds costs.1)
  have ts:=((gg.clm_apply uc').clm_apply tt).eventually (Iio_mem_nhds costs.2)
  have aps:∀ᶠ z:V in 𝓝 atPnt,0<a z.2.2:=aa.eventually (Ioi_mem_nhds ap)
  have bps:∀ᶠ z:V in 𝓝 atPnt,0<b z.2.2:=bb.eventually (Ioi_mem_nhds bp)
  filter_upwards [ut.eventually source,ut.eventually openW.2,ut.eventually ((fs.of_le (show (1:WithTop ENat)≤∞ by simp)).eventually (by simp)),qs,ts,aps,bps] with z inside ext smooth qneg tneg az bz
  intro pos w v
  let r:=z.2.1;let y:=z.2.2;let s:=z.1
  have sky:J w∈A.side:=ext (mul_pos pos (mul_pos az (Real.exp_pos _))) (mul_pos pos (mul_pos bz (Real.exp_pos _)))
  have d1:HasDerivAt (fun u:ℝ=>r*(a y*Real.exp u)) (r*(a y*Real.exp s)) s:=((Real.hasDerivAt_exp s).const_mul (a y)).const_mul r
  have dm:HasDerivAt (fun u:ℝ=>Real.exp (-u)) (-Real.exp (-s)) s:=by
    simpa only [Function.comp_def,neg_mul,mul_neg,neg_one_mul,mul_one,id_eq] using (Real.hasDerivAt_exp (-s)).comp s ((hasDerivAt_id' s).neg)
  have d2:HasDerivAt (fun u:ℝ=>r*(b y*Real.exp (-u))) (r* (-(b y*Real.exp (-s)))) s:=by
    simpa only [mul_neg] using (dm.const_mul (b y)).const_mul r
  have du:HasDerivAt (fun u=>Z u z.2) (r • D s y) s:=by
    simpa only [Z,D,Prod.smul_mk,smul_eq_mul,smul_zero] using d1.prodMk (d2.prodMk (hasDerivAt_const s y))
  have sf:ContDiffAt ℝ 1 f (uv z):=smooth
  have derivative:=sf.differentiableAt (by decide : (1:WithTop ENat)≠0) |>.hasFDerivAt
  have dir:=derivative.comp_hasDerivAt s du
  rw [map_smul] at dir
  have rr:chartB (coordTensor H.g p) (e (J w)) (vc z) (vc z)=H.g (J w) (chartBackward p (J w) (vc z)) (chartBackward p (J w) (vc z)):=chartB_read_at_source H.g p (J w) inside _ _
  have rt:=chartB_read_at_source H.g p (J w) inside (vc z) (ti (f w))
  have tiw : chartBackward p (J w) (ti (f w))=H.timeDirection (J w) := phys (J w) inside
  rw [tiw] at rt
  have neg:H.g (J w) (chartBackward p (J w) (vc z)) (chartBackward p (J w) (vc z))<0:=by rw [←rr];exact qneg
  have sgn:H.g (J w) (chartBackward p (J w) (vc z)) (H.timeDirection (J w))<0:=by rw [←rt];exact tneg
  refine ⟨sky,inside,dir,?_,?_⟩
  · change H.g (J w) (chartBackward p (J w) (r • vc z)) (chartBackward p (J w) (r • vc z))<0
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg pos (mul_neg_of_pos_of_neg pos neg)
  · change H.g (J w) (chartBackward p (J w) (r • vc z)) (H.timeDirection (J w))<0
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg pos sgn
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_finite_logarithmic_time_strip_of_the_true_signed_exponential_of_a_native_double_mark_has_one_common_positive_radial_angular_neighbourhood_and_a_real_future_timelike_clock_at_every_time