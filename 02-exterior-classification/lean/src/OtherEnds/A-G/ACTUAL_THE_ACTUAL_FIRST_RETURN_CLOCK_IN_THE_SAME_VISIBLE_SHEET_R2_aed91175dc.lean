import TOD6_OTHER_END_ACTUAL_THE_JOINT_LOCAL_FLOW_OF_EACH_ACTUAL_SMOOTH_SPATIAL_CORNER_AXIS_RESTARTS_ON_ONE_COMMON_SMALL_TIME_BOX_IN_ITS_ORIGINAL_PHYSICAL_COORDINATES_R2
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

theorem a_transverse_first_return_of_the_real_local_flow_and_its_genuine_lip_label_invert_the_outgoing_lip_flow_in_both_directions_on_original_neighborhoods
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace V]
    (z:E) (v:V) (q:E→ℝ) (P:E×ℝ→E) (T:E→ℝ) (π:E→V) (L:V→E)
    (r:ℝ) (rp:0<r) (d:ℝ) (rd:r≤d) (lc:ContinuousAt L v) (lz:L v=z) (li:Function.Injective L)
    (tc:ContinuousAt T z) (tz:T z=0) (pc:ContinuousAt P (z,(0:ℝ)))
    (start:∀x∈ball z d,P (x,0)=x)
    (restart:∀x∈ball z r,∀u∈Ioo (-r) r,∀t∈Ioo (-r) r,P (P (x,u),t)=P (x,u+t))
    (hit:∀ᶠ x in 𝓝 z,P (x,T x)=L (π x) ∧ ∀s∈Ioo (-d) d,q (P (x,s))=0 ↔ s=T x)
    (lip:∀ᶠ y in 𝓝 v,q (L y)=0):
    (∀ᶠ x in 𝓝 z,P (L (π x),-(T x))=x) ∧
      ∀ᶠ a in 𝓝 (v,(0:ℝ)),T (P (L a.1,a.2))= -a.2 ∧ π (P (L a.1,a.2))=a.1:=by
  let I:=Ioo (-r) r
  have dp:0<d:=rp.trans_le rd
  have it:(0:ℝ)∈I:=⟨neg_lt_zero.mpr rp,rp⟩
  have rev{u:ℝ}(h:u∈I): -u∈I:=⟨neg_lt_neg h.2,by linarith [h.1]⟩
  have big{u:ℝ}(h:u∈I):u∈Ioo (-d) d:=⟨(neg_le_neg rd).trans_lt h.1,h.2.trans_le rd⟩
  have forward(x:E)(xb:x∈ball z r)(u:ℝ)(ut:u∈I):P (P (x,u),-u)=x:=by
    rw [restart x xb u ut (-u) (rev ut),add_neg_cancel]
    exact start x (ball_subset_ball rd xb)
  have tt:Tendsto T (𝓝 z) (𝓝 (0:ℝ)):=tz ▸ tc.tendsto
  have z0:P (z,0)=z:=start z (mem_ball_self dp)
  have lt:Tendsto L (𝓝 v) (𝓝 z):=lz ▸ lc.tendsto
  have lf:Tendsto (fun a:V×ℝ=>L a.1) (𝓝 (v,(0:ℝ))) (𝓝 z):=lt.comp (continuous_fst.tendsto _)
  have snd:Tendsto (fun a:V×ℝ=>a.2) (𝓝 (v,(0:ℝ))) (𝓝 (0:ℝ)):=continuous_snd.tendsto _
  have pair:Tendsto (fun a:V×ℝ=>(L a.1,a.2)) (𝓝 (v,(0:ℝ))) (𝓝 (z,(0:ℝ))):=lf.prodMk_nhds snd
  have pt:Tendsto (fun a:V×ℝ=>P (L a.1,a.2)) (𝓝 (v,(0:ℝ))) (𝓝 z):=(show Tendsto P (𝓝 (z,(0:ℝ))) (𝓝 z) by simpa only [z0] using pc.tendsto).comp pair
  constructor
  · filter_upwards [ball_mem_nhds z rp,tt.eventually (isOpen_Ioo.mem_nhds it),hit] with x xb t h
    rw [←h.1]
    exact forward x xb (T x) t
  · filter_upwards [lf.eventually (ball_mem_nhds z rp),snd.eventually (isOpen_Ioo.mem_nhds it),pt.eventually hit,(continuous_fst.tendsto (v,(0:ℝ))).eventually lip] with a xb atime aux endq
    let x:=P (L a.1,a.2)
    have back:P (x,-a.2)=L a.1:=forward _ xb a.2 atime
    have r0:q (P (x,-a.2))=0:=(congrArg q back).trans endq
    have tau:T x= -a.2:=((aux.2 (-a.2) (big (rev atime))).mp r0).symm
    refine ⟨tau,li ?_⟩
    have lquit:P (x,T x)=L (π x):=aux.1
    rw [tau,back] at lquit
    exact lquit.symm
end
end EMClassification
#print axioms EMClassification.a_transverse_first_return_of_the_real_local_flow_and_its_genuine_lip_label_invert_the_outgoing_lip_flow_in_both_directions_on_original_neighborhoods
