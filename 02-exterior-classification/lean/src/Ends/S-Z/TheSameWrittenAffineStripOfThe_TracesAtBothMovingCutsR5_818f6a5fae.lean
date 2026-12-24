import C30RSeatEndsTheSameElectrovacNormalConnectionComparesActualAffineStripsInTheGivenAngularParameterSpace
import C30RSeatEndsTheActualCenteredAffineFlowOfAnArbitrarilyChosenOriginalOrdinaryRoomPaysItsWrittenParallelRadicalFieldAndItsExactNativeGraphCoordinatesR4
import TOD6_OTHER_END_ACTUAL_ANY_TRUE_TWICE_DIFFERENTIABLE_PARAMETRIZATION_OF_THE_ORIGINAL_HORIZON_WITH_A_NULL_TIME_COLUMN_HAS_ITS_OWN_CLOCK_IN_THE_PHYSICAL_RADICAL_WITHOUT_A_CHOICE_OF_AFFINE_SPEED
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_DEFINING_HEIGHT_AND_ITS_TRUE_RADICAL_ON_AN_ORIGINAL_ORDINARY_SHEET_HAVE_THE_FULL_SMOOTH_GERM_OF_THE_ORIGINAL_INPUT
import TOD6_HORIZON_PHYSICAL_AFFINE_CONNECTION_COVARIANT_R5

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem transportFromGraphFrame
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(L:SpaceTimeModel≃L[ℝ] SpaceTimeModel)
    (j K:E→SpaceTimeModel)(z w:E)(js:DifferentiableAt ℝ j z)(ks:DifferentiableAt ℝ K z)
    (fit:j z∈(extChartAt STModel p).target):
    let q:=extChartAt STModel p p;let g:=coordTensor H.g p;let G:=nullFluxBoxMetric g q L
    let J:=fun x:E=>L.symm (j x-q);let V:=fun x:E=>L.symm (K x)
    L (normCutPullNabla G J V z w)=normCutPullNabla g j K z w:=by
  intro q g G J V
  have recov:q+L (J z)=j z:=by change q+L (L.symm (j z-q))=j z;rw [L.apply_symm_apply];abel
  have hp:q+L (J z)∈(extChartAt STModel p).target:=recov.symm ▸ fit
  have Γ:=horizon_affine_metric_connection_slots g q (J z) L (coordTensor_symm H.g H.lorentz p)
    (chartB_symm H.g H.lorentz p _) (actualMetricJetAt H.g H.g_smooth p _ hp)
    (actualWritten_lorentz_det_negative H.g H.lorentz p hp) (H.actual_horizon_affine_connection_and_jet p q L hp).2
  have df:HasFDerivAt J (L.symm.toContinuousLinearMap.comp (fderiv ℝ j z)) z:=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp z (js.hasFDerivAt.sub_const q)
  have dv:HasFDerivAt V (L.symm.toContinuousLinearMap.comp (fderiv ℝ K z)) z:=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp z ks.hasFDerivAt
  unfold normCutPullNabla
  rw [map_add,Γ,recov,df.fderiv,dv.fderiv];simp [V]

private theorem sameConnectionGerm {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (g:Cov2){p k q l:E→SpaceTimeModel}{z:E}(hp:p=ᶠ[𝓝 z]q)(hk:k=ᶠ[𝓝 z]l)(v:E):
    normCutPullNabla g p k z v=normCutPullNabla g q l z v:=by
  unfold normCutPullNabla
  rw [hp.fderiv_eq,hk.fderiv_eq,hp.self_of_nhds,hk.self_of_nhds]

set_option maxHeartbeats 1600000 in
/-- The price of comparing two physical null cuts, expressed in their original
spacetime chart (not in a different abstract bundle). The affine normalization,
the equality with the fixed physical gradient, the scale of that equality,
and its derivative are recovered from the affine strip's own position and
velocity. Only the physical null-geodesic identities are consumed. -/
theorem every_true_affine_strip_in_an_actual_ordinary_horizon_reads_one_physical_normal_covector_in_the_original_spacetime_chart_on_all_its_variable_cuts
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    {H:ClassificationInput (M:=M) (S:=S)}(p:M){O:Set M}(D:H.ActualHorizonGraphBox p O)
    (rig:D.OriginalSmoothPhysicalHorizon)(price:ActualOrdinaryAffineNormalRoomPrice D)
    (j K:ℝ×Y→SpaceTimeModel)(j0:j 0=extChartAt STModel p p)
    (sheets:∀ᶠ z:ℝ×Y in 𝓝 0,
        (extChartAt STModel p).symm (j z)∈H.HplusClosed ∧ j z∈(extChartAt STModel p).target ∧
        ContDiffAt ℝ (1+1) j z ∧ ContDiffAt ℝ (1+1) K z ∧ K z≠0 ∧
        chartB (coordTensor H.g p) (j z) (K z) (K z)=0 ∧ fderiv ℝ j z (1,0)=K z ∧
        normCutPullNabla (coordTensor H.g p) j K z (1,0)=0):
    ∃(W:Set (ℝ×Y))(β:(ℝ×Y)→(ℝ×Y)→L[ℝ]ℝ),IsOpen W ∧ (0:ℝ×Y)∈W ∧
      (∀z∈W,∀v:ℝ×Y,normCutPullNabla (coordTensor H.g p) j K z v=β z v • K z) ∧
      (∀z∈W,β z (1,0)=0) ∧
      ∀(y:Y)(a b:ℝ),a≤b→(∀s∈Icc a b,(s,y)∈W)→∀(u:Y)(t₀ t₁:ℝ),β (a,y) (t₀,u)=β (b,y) (t₁,u):=by
  classical
  let E:=ℝ×Y;let w:E:=(1,0);let q:=extChartAt STModel p p;let g:=coordTensor H.g p
  let G:=nullFluxBoxMetric g q D.L;let f:=horizonActualGraphDefining D.b;let k:=chartGradient G f
  let X:=fun y:SpaceModel=>fluxBoxFrame 1 (by norm_num) (D.b y,y)
  let J:=fun x:E=>D.L.symm (j x-q);let V:=fun x:E=>D.L.symm (K x)
  let u:=nullAreaGraphProjection∘J
  have J0:J 0=0:=by change D.L.symm (j 0-q)=0;rw [j0,sub_self,map_zero]
  have reg:∀ᶠ z:E in 𝓝 0,ContDiffAt ℝ (1+1) J z ∧ ContDiffAt ℝ (1+1) V z ∧ ContDiffAt ℝ (1+1) u z:=by
    filter_upwards [sheets] with z h
    have dJ:ContDiffAt ℝ (1+1) J z:=D.L.symm.contDiff.contDiffAt.comp z (h.2.2.1.sub contDiffAt_const)
    exact ⟨dJ,D.L.symm.contDiff.contDiffAt.comp z h.2.2.2.1,nullAreaGraphProjection.contDiff.contDiffAt.comp z dJ⟩
  have Jt:Tendsto J (𝓝 (0:E)) (𝓝 0):=J0 ▸ reg.self_of_nhds.1.continuousAt.tendsto
  have u0:u 0=0:=by simp [u,Function.comp_def,J0]
  have ut:Tendsto u (𝓝 (0:E)) (𝓝 0):=u0 ▸ reg.self_of_nhds.2.2.continuousAt.tendsto
  have back(z:E):q+D.L (J z)=j z:=by change q+D.L (D.L.symm (j z-q))=j z;rw [D.L.apply_symm_apply];abel
  have writtenVel:∀ᶠ z:E in 𝓝 0,fderiv ℝ J z w=V z ∧ V z≠0:=by
    filter_upwards [sheets] with z h
    obtain ⟨_,_,sj,_,nk,_,v,_⟩:=h
    have dd:HasFDerivAt J (D.L.symm.toContinuousLinearMap.comp (fderiv ℝ j z)) z:=
      D.L.symm.toContinuousLinearMap.hasFDerivAt.comp z ((sj.differentiableAt (by norm_num)).hasFDerivAt.sub_const q)
    refine ⟨?_,?_⟩
    · rw [dd.fderiv,ContinuousLinearMap.comp_apply,v];rfl
    · intro n;exact nk ((D.L.apply_symm_apply (K z)).symm.trans ((congrArg D.L n).trans D.L.map_zero))
  have raw:∀ᶠ z:E in 𝓝 0,f (J z)=0 ∧ chartB G (J z) (fderiv ℝ J z w) (fderiv ℝ J z w)=0:=by
    have eq:=Jt.eventually (D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness rig).2.2
    filter_upwards [sheets,eq,writtenVel] with z h gjet col
    obtain ⟨face,_,_,_,_,null,_,_⟩:=h
    constructor
    · apply gjet.1.mp;rw [back];exact face
    · rw [col.1];change chartB (nullFluxBoxMetric g q D.L) (J z) (D.L.symm (K z)) (D.L.symm (K z))=0
      rw [nullFluxBoxMetric_bilinear,back,D.L.apply_symm_apply];exact null
  have face:∀ᶠ z:E in 𝓝 0,X (u z)=J z:=(Jt.eventually
    (D.the_true_zero_height_germ_itself_owns_its_original_smooth_graph_its_totally_geodesic_tangent_accelerations_and_every_radical_annihilator_needed_for_screen_descent rig)).and raw |>.mono (fun _ h=>(h.1 h.2.1).1)
  have line:=D.every_genuine_C2_parametrization_of_the_same_original_null_sheet_with_a_null_clock_column_has_that_column_in_its_actual_radical_at_every_nearby_point rig J w J0 reg.self_of_nhds.1 raw
  obtain ⟨s,sp,strip⟩:=the_true_regular_ordinary_horizon_graph_pays_equal_normal_connection_traces_at_its_variable_height_cuts_on_every_actual_affinely_parametrized_strip_for_the_given_angular_parameter_space D price
  obtain ⟨r,rp,own⟩:=price
  have disk:=ut.eventually (ball_mem_nhds (0:SpaceModel) rp)
  have small:=ut.eventually (ball_mem_nhds (0:SpaceModel) sp)
  have mat:∀ᶠ z:E in 𝓝 0,∃b:ℝ,V z=b • k (X (u z)):=by
    filter_upwards [face,line,writtenVel] with z v h Vz
    obtain ⟨c,cj⟩:=h;exact ⟨c,by rw [v,←Vz.1];exact cj⟩
  have kn:k (X (u 0))≠0:=(own _ disk.self_of_nhds).2.2.1
  obtain ⟨i,hi⟩:∃i:Ix4,k (X (u 0)) i≠0:=by
    by_contra! no
    exact kn (by ext i;exact no i)
  let component:SpaceTimeModel→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 4=>ℝ) i
  let v₀:=fun z:E=>k (X (u z))
  have frame:∀ᶠ z:E in 𝓝 0,ContDiffAt ℝ (1+1) v₀ z:=by
    filter_upwards [reg,disk] with z rs hz
    obtain ⟨dx,dk,_⟩:=own _ hz
    have α : ContDiffAt ℝ (1+1) X (u z):=dx
    have β : ContDiffAt ℝ (1+1) k (X (u z)):=dk
    have joint : ContDiffAt ℝ (1+1) (k∘X) (u z):=β.comp (u z) α
    exact joint.comp z rs.2.2
  have openDen:∀ᶠ z:E in 𝓝 0,component (v₀ z)≠0:=
    (component.continuous.continuousAt.comp frame.self_of_nhds.continuousAt).eventually_ne hi
  let scale:=fun z:E=>component (V z)/component (v₀ z)
  have read:∀ᶠ z:E in 𝓝 0,ContDiffAt ℝ (1+1) scale z ∧ scale z≠0 ∧ V z=scale z • v₀ z:=by
    filter_upwards [reg,frame,openDen,mat,writtenVel] with z rs fr den ⟨c,eq⟩ vel
    have rat:scale z=c:=by
      change component (V z)/component (v₀ z)=c
      rw [eq,map_smul];change (c*component (v₀ z))/component (v₀ z)=c
      exact mul_div_cancel_right₀ c den
    refine ⟨(component.contDiff.contDiffAt.comp z rs.2.1).div (component.contDiff.contDiffAt.comp z fr) den,?_,rat.symm ▸ eq⟩
    intro zero;apply vel.2;rw [eq,←rat,zero,zero_smul]
  let target:=fun z:E=>X (u z);let Wfield:=fun z:E=>scale z • v₀ z
  have positions:target=ᶠ[𝓝 (0:E)]J:=face
  have vectors:Wfield=ᶠ[𝓝 (0:E)]V:=read.mono (fun _ h=>h.2.2.symm)
  let Good:=fun z:E=>u z∈ball (0:SpaceModel) s ∧ ContDiffAt ℝ (1+1) u z ∧ ContDiffAt ℝ (1+1) scale z ∧ scale z≠0 ∧
    (∃(l:SpaceModel)(c:ℝ),fderiv ℝ X (u z) l=k (X (u z)) ∧ fderiv ℝ u z w=c • l) ∧
    normCutPullNabla G target Wfield z w=0
  have near:∀ᶠ z:E in 𝓝 0, Good z ∧ target=ᶠ[𝓝 z]J ∧ Wfield=ᶠ[𝓝 z]V ∧
    DifferentiableAt ℝ j z ∧ DifferentiableAt ℝ K z ∧ j z∈(extChartAt STModel p).target:=by
    filter_upwards [small,reg,read,disk,eventually_eventually_nhds.mpr positions,eventually_eventually_nhds.mpr vectors,writtenVel,sheets] with z sz rs sc hz f g₁ vel S₀
    obtain ⟨_,fit,dj,dk,_,_,_,par⟩:=S₀
    have xJ : DifferentiableAt ℝ X (u z) := (own _ hz).1.differentiableAt (by norm_num)
    have tang:fderiv ℝ X (u z) (fderiv ℝ u z w)=V z:=by
      have lineEq : target=ᶠ[𝓝 z]J := f
      have eq:=lineEq.fderiv_eq (𝕜:=ℝ);change fderiv ℝ (X∘u) z=fderiv ℝ J z at eq
      rw [fderiv_comp z xJ (rs.2.2.differentiableAt (by norm_num))] at eq
      exact (DFunLike.congr_fun eq w).trans vel.1
    have sj:=dj.differentiableAt (by norm_num);have sk:=dk.differentiableAt (by norm_num)
    refine ⟨⟨sz,rs.2.2,sc.1,sc.2.1,⟨(scale z)⁻¹ • fderiv ℝ u z w,scale z,?_,?_⟩,?_⟩,f,g₁,sj,sk,fit⟩
    · rw [map_smul,tang,sc.2.2,smul_smul,inv_mul_cancel₀ sc.2.1,one_smul]
    · rw [smul_smul,mul_inv_cancel₀ sc.2.1,one_smul]
    · rw [sameConnectionGerm G f g₁ w]
      apply D.L.injective
      rw [map_zero,transportFromGraphFrame H p D.L j K z w sj sk fit];exact par
  obtain ⟨W,sub,wo,center⟩:=_root_.mem_nhds_iff.mp near
  obtain ⟨inside,horiz,trace⟩:=strip (Y:=Y) W u scale wo (fun z hz=>(sub hz).1)
  let β:=nativeOrdinaryPulledNormalForm (horizonGeneratorPulledEta G X k (eAxis 0)) u (Real.log∘scale)
  refine ⟨W,β,wo,center,?_,horiz,trace⟩
  intro z hz v
  obtain ⟨_,fp,vp,dj,dk,fit⟩:=sub hz
  have got:normCutPullNabla G target Wfield z v=β z v • Wfield z := inside z hz v
  have tr:D.L (normCutPullNabla G J V z v)=normCutPullNabla g j K z v:=transportFromGraphFrame H p D.L j K z v dj dk fit
  have jet:normCutPullNabla G J V z v=normCutPullNabla G target Wfield z v:=(sameConnectionGerm G fp vp v).symm
  have value:D.L (Wfield z)=K z := (congrArg D.L vp.self_of_nhds).trans (D.L.apply_symm_apply (K z))
  calc
    normCutPullNabla g j K z v = D.L (normCutPullNabla G J V z v) := tr.symm
    _ = D.L (β z v • Wfield z) := congrArg D.L (jet.trans got)
    _ = β z v • D.L (Wfield z) := D.L.map_smul _ _
    _ = β z v • K z := congrArg (fun t:SpaceTimeModel=>β z v • t) value

/-- End-to-end incidence: start at an original ordinary horizon point and take
the **specified**, possibly unrelated, angular room A. The electrovac graph
witness may be chosen independently; the covector is returned on A's own
physical maximal affine geodesics in its original spacetime chart. -/
theorem each_preselected_ordinary_physical_room_of_the_original_horizon_has_its_own_maximal_affine_position_velocity_and_angle_connection_with_all_variable_cut_traces
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(ord:p∈H.Hplus)(A:OriginalNormalizedSmoothNullLeafRoom H p):
    let E:=OriginalOneSheetWidePlane;let e:=extChartAt STModel p
    let G:=coordTensor H.g p;let j:=fun y:E=>A.trueAffineExtendedRoom (y,0)
    let v:=fun y:E=>fderiv ℝ j y (1,0)
    ∃(r a:E→ℝ)(ψ:(ℝ×ℝ)×ℝ→ℝ)(W:Set E)(β:E→E→L[ℝ]ℝ),
      let u:=fun z:E=>(ψ (z.2,z.1),z.2);let J:=j∘u;let K:=fun z:E=>(a (u z))⁻¹ • v (u z)
      ContDiffAt ℝ ∞ ψ 0 ∧ ψ 0=0 ∧
      (∀ᶠ y:ℝ×ℝ in 𝓝 0,r (0,y)=0 ∧ a (0,y)=1) ∧
      (∀ᶠ z:E in 𝓝 0,ContDiffAt ℝ ∞ r z ∧ ContDiffAt ℝ ∞ a z ∧ ψ (z.2,r z)=z.1) ∧
      IsOpen W ∧ (0:E)∈W ∧
      (∀z∈W,∀b:E,normCutPullNabla G J K z b=β z b • K z) ∧ (∀z∈W,β z (1,0)=0) ∧
      (∀(y:ℝ×ℝ)(h t:ℝ),h≤t→(∀s∈Icc h t,(s,y)∈W)→∀(b:ℝ×ℝ)(v₀ v₁:ℝ),β (h,y) (v₀,b)=β (t,y) (v₁,b)) ∧
      ∀ᶠ z:E in 𝓝 0, r (u z)=z.1 ∧ 0<a (u z) ∧ J z∈e.target ∧
        ContDiffAt ℝ (1+1) J z ∧ ContDiffAt ℝ (1+1) K z ∧ K z≠0 ∧
        let seed:=phaseOut p (j (0,z.2),v (0,z.2))
        z.1∈H.originalCenteredAffineDomain seed ∧ H.originalCenteredAffinePhase seed z.1=phaseOut p (J z,K z):=by
  intro E e G j v
  obtain ⟨r,a,ψ,ψs,ψ0,cal,rr,geom⟩:=the_original_normalized_ordinary_room_has_a_fixed_regular_affine_strip_with_the_same_maximal_physical_phase_and_parallel_radical_everywhere H p ord A
  let u:=fun z:E=>(ψ (z.2,z.1),z.2);let J:=j∘u
  let K:=fun z:E=>(a (u z))⁻¹ • v (u z)
  have zero:u 0=0:=Prod.ext ψ0 rfl
  have uz:ContDiffAt ℝ ∞ u 0:=(ψs.comp (f:=fun z:E=>(z.2,z.1)) 0 (contDiff_snd.prodMk contDiff_fst).contDiffAt).prodMk contDiff_snd.contDiffAt
  have ut:Tendsto u (𝓝 (0:E)) (𝓝 0):=by simpa only [zero] using uz.continuousAt.tendsto
  let L:=fun z:E=>(z,(0:ℝ))
  have lt:Tendsto L (𝓝 (0:E)) (𝓝 0):=(continuous_id.prodMk continuous_const).tendsto 0
  have box:=ut.eventually (lt.eventually A.the_true_ordinary_generator_flow_box_after_inserting_its_original_physical_spacetime_chart_has_bijective_differential_and_all_orders_regularities_throughout_one_genuine_neighborhood)
  have j0:J 0=e p:=by change j (u 0)=_;rw [zero];exact congrArg e A.to_zero
  obtain ⟨V,_,_,⟨D⟩,vanish⟩:=H.original_future_horizon_box_and_zero ord.1 ord.2
  have price:=the_very_same_original_horizon_graph_with_its_physical_zero_area_identity_owns_its_entire_affine_normal_connection_price D vanish
  obtain ⟨W,β,wo,mem,norm,hori,trace⟩:=every_true_affine_strip_in_an_actual_ordinary_horizon_reads_one_physical_normal_covector_in_the_original_spacetime_chart_on_all_its_variable_cuts p D
    (D.original_horizon_physical_rigidity_of_its_own_zero_box vanish) price J K j0 (by
      filter_upwards [geom,box] with z g room
      obtain ⟨_,_,face,fit,Js,Ks,nz,null,vel,par,_⟩:=g
      refine ⟨?_,fit,Js,Ks,nz,null,vel,par⟩
      change e.symm (e (A.actualTimeAngleSweep (u z)))∈H.HplusClosed
      have actual:A.actualTimeAngleSweep (u z)∈e.source:=room.2.1
      rw [e.left_inv actual];exact face)
  refine ⟨r,a,ψ,W,β,ψs,ψ0,cal,rr,wo,mem,norm,hori,trace,?_⟩
  filter_upwards [geom] with z g
  obtain ⟨back,pos,_,fit,Js,Ks,nz,_,_,_,ph⟩:=g
  exact ⟨back,pos,fit,Js,Ks,nz,ph⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_preselected_ordinary_physical_room_of_the_original_horizon_has_its_own_maximal_affine_position_velocity_and_angle_connection_with_all_variable_cut_traces
