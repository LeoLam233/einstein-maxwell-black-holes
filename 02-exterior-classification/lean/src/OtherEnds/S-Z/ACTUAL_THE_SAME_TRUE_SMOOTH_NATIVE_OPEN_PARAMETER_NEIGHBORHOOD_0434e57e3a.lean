import TOD4_TOD5_S1_ACTUAL_LOCAL_SMOOTH_INWARD_VECTOR_HAS_ITS_OWN_TRUE_FLOW_BOX
import DOC_ACTUAL_FLOWBOX_JOINT_DERIVATIVE
import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_CENTRAL_JET_INVERSE_R2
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

theorem the_actual_original_smooth_generator_flow_through_a_native_three_column_slice_has_its_true_germs_and_the_prescribed_four_column_jacobian_at_full_original_smoothness_on_one_common_open_parameter_room
    (K:SpaceTimeModel→SpaceTimeModel) (smooth:ContDiff ℝ ∞ K)
    (J:OriginalGeneratorTubeParameters≃L[ℝ]SpaceTimeModel)
    (align:J (1,(0,0))=K 0):
    ∃ Φ:OriginalGeneratorTubeParameters→SpaceTimeModel, Φ 0=0 ∧
      ContDiffAt ℝ ∞ Φ 0 ∧ (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,ContDiffAt ℝ ∞ Φ q) ∧ HasFDerivAt Φ J.toContinuousLinearMap 0 ∧
      (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,HasDerivAt (fun s:ℝ=>Φ (s,q.2)) (K (Φ q)) q.1) ∧
      (∀ᶠ b:(ℝ×ℝ)×ℝ in 𝓝 0,Φ (0,b)=J (0,b)):=by
  obtain ⟨U,τ,ψ,W,Uo,zU,tpos,at0,ode,Wo,zW,_,joint⟩:=Tod4.actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow K smooth 0
  let Q:=OriginalGeneratorTubeParameters
  let T:Q→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ _ _
  let k:=K 0
  let P:Q→L[ℝ]SpaceTimeModel:=J.toContinuousLinearMap-T.smulRight k
  have spatial (q:Q):P q=J (0,q.2):=by
    have eq:q=(q.1 • (1,(0,0)):Q)+(0,q.2):=by
      apply Prod.ext
      · change q.1=q.1*(1:ℝ)+0
        ring
      · change q.2=q.1 • (0:(ℝ×ℝ)×ℝ)+q.2
        rw [smul_zero,zero_add]
    calc
      P q=J q-q.1 • k:=rfl
      _=J (0,q.2):=by
        conv_lhs => arg 1; rw [eq,map_add,map_smul,align]
        abel
  let S:Q→L[ℝ](ℝ×SpaceTimeModel):=T.prod P
  let A:ℝ×SpaceTimeModel→SpaceTimeModel:=fun y=>ψ (y.2,y.1)
  let Φ:=A ∘ S
  have uNear:∀ᶠ y:SpaceTimeModel in 𝓝 0,y∈U:=Uo.mem_nhds zU
  have atg:∀ᶠ y:SpaceTimeModel in 𝓝 0,A (0,y)=y:=uNear.mono fun y hy=>at0 y hy
  have clock:A (0,0)=0:=at0 0 zU
  have tt:(0:ℝ)∈Ioo (-τ) τ:=⟨neg_lt_zero.mpr tpos,tpos⟩
  have dA:HasDerivAt (fun t:ℝ=>A (t,0)) (K 0) 0:=by
    have d:=ode 0 zU 0 tt
    change HasDerivAt (fun t:ℝ=>A (t,0)) (K (A (0,0))) 0 at d
    rwa [clock] at d
  have xy:ContDiffAt ℝ ∞ A ((0:ℝ),(0:SpaceTimeModel)):=by
    have w:ContDiffAt ℝ ∞ ψ ((0:SpaceTimeModel),(0:ℝ)):=(joint _ zW).contDiffAt (Wo.mem_nhds zW)
    let swap:(ℝ×SpaceTimeModel)→SpaceTimeModel×ℝ:=fun y=>(y.2,y.1)
    have sm:ContDiffAt ℝ ∞ swap (0:ℝ×SpaceTimeModel):=contDiffAt_snd.prodMk contDiffAt_fst
    have w':ContDiffAt ℝ ∞ ψ (swap 0):=w
    change ContDiffAt ℝ ∞ (ψ ∘ swap) (0:ℝ×SpaceTimeModel)
    exact w'.comp (0:ℝ×SpaceTimeModel) sm
  have dA':DifferentiableAt ℝ A ((0:ℝ),(0:SpaceTimeModel)):=xy.differentiableAt (by decide)
  have s0:S (0:Q)=0:=map_zero _
  have jac:(fderiv ℝ A 0).comp S=J.toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext
    intro q
    change fderiv ℝ A ((0:ℝ),(0:SpaceTimeModel)) (q.1,P q)=J q
    rw [actualFlowboxWritten_fderiv A 0 (K 0) dA' dA atg]
    change q.1 • k+(J q-q.1 • k)=J q
    abel
  have dj:HasFDerivAt Φ J.toContinuousLinearMap 0:=by
    have atS:HasFDerivAt A (fderiv ℝ A 0) (S (0:Q)):=s0.symm ▸ dA'.hasFDerivAt
    have step:=atS.comp 0 S.hasFDerivAt
    rwa [jac] at step
  have p0:Φ 0=0:=by change A (S 0)=0;rw [s0];exact clock
  have cS:ContDiffAt ℝ ∞ A (S (0:Q)):=s0.symm ▸ xy
  have PU:∀ᶠ q:Q in 𝓝 0,P q∈U:=by
    have h:ContinuousAt P (0:Q):=P.continuous.continuousAt
    exact h.eventually (P.map_zero.symm ▸ Uo.mem_nhds zU)
  have time:∀ᶠ q:Q in 𝓝 0,q.1∈Ioo (-τ) τ:=continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds tt)
  let i:=fun q:Q=>(P q,q.1)
  have ic:Continuous i:=P.continuous.prodMk continuous_fst
  have iz:i 0=(0,0):=Prod.ext P.map_zero rfl
  have native:∀ᶠ q:Q in 𝓝 0,i q∈W:=ic.continuousAt.eventually (Wo.mem_nhds (iz.symm ▸ zW))
  have allOrders:∀ᶠ q:Q in 𝓝 0,ContDiffAt ℝ ∞ Φ q:=by
    filter_upwards [native] with q hq
    exact ((joint _ hq).contDiffAt (Wo.mem_nhds hq)).comp q (P.contDiff.contDiffAt.prodMk contDiffAt_fst)
  refine ⟨Φ,p0,cS.comp _ S.contDiff.contDiffAt,allOrders,dj,?_,?_⟩
  · filter_upwards [PU,time] with q hq hτ
    have value:Φ q=ψ (J (0,q.2),q.1):=by change ψ (P q,q.1)=_;rw [spatial]
    rw [value]
    apply (ode (J (0,q.2)) ((spatial q) ▸ hq) q.1 hτ).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s=>by change ψ (P (s,q.2),s)=_;rw [spatial]
  · let l:=fun b:((ℝ×ℝ)×ℝ)=>((0:ℝ),b)
    have lc:ContinuousAt l 0:=continuousAt_const.prodMk continuousAt_id
    have l0:l 0=0:=rfl
    filter_upwards [lc.tendsto.eventually (l0.symm ▸ PU)] with b hb
    change ψ (P (0,b),0)=J (0,b)
    exact (at0 (P (0,b)) hb).trans (spatial (0,b))
end
end EMClassification
#print axioms EMClassification.the_actual_original_smooth_generator_flow_through_a_native_three_column_slice_has_its_true_germs_and_the_prescribed_four_column_jacobian_at_full_original_smoothness_on_one_common_open_parameter_room
