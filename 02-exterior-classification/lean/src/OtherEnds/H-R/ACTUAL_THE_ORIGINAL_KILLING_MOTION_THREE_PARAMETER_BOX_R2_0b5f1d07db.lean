import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
import TOD6_OTHER_END_ACTUAL_THE_TRUE_STATIONARY_ISOMETRY_BETWEEN_ANY_TWO_ORDINARY_NULL_FOLIATION_ROOMS_HAS_ITS_OWN_C2_TRANSVERSE_TWO_LABEL_TRANSITION_INDEPENDENT_OF_GENERATOR_TIME_ON_A_COMMON_BOX_R5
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_same_actual_stationary_motion_in_arbitrary_ordinary_rooms_has_one_jointly_smooth_angular_readout_on_a_uniform_box_independent_of_all_true_source_generator_times
    {H:ClassificationInput (M:=M) (S:=S)} {p q:M} (A:OriginalNormalizedSmoothNullLeafRoom H p)
    (B:OriginalNormalizedSmoothNullLeafRoom H q) (s₀:ℝ) (centre:H.flow.eval s₀ p=q):
    let E:=ℝ×ℝ
    let P:=fun b:ℝ×E=>(B.read (H.flow.eval (s₀+b.1) (A.toPhysical (0,(b.2,0))))).2.1
    (∀ᶠ b in 𝓝 (0:ℝ×E),ContDiffAt ℝ ∞ P b) ∧ ∃r>0,∀w∈ball (0:ℝ×E) r,∀t∈Ioo (-r) r,
    (B.read (H.flow.eval (s₀+w.1) (A.toPhysical (t,(w.2,0))))).2.1=P w:=by
  intro E P
  let X:=ℝ×E
  let φ:=fun a:ℝ×M=>H.flow.eval a.1 a.2
  let i:=fun b:X=>(show OriginalGeneratorTubeParameters from (0,(b.2,0)))
  let T:=fun b:X=>s₀+b.1
  let Q:=fun b:X=>H.flow.eval (T b) (A.toPhysical (i b))
  have i0:i 0=0:=rfl
  have is:ContDiff ℝ ∞ i:=contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)
  have ts:ContDiff ℝ ∞ T:=contDiff_const.add contDiff_fst
  have it:Tendsto i (𝓝 (0:X)) (𝓝 0):=is.continuous.tendsto 0
  have q0:Q 0=q:=by change H.flow.eval (s₀+0) (A.toPhysical (i 0))=q;rw [add_zero,i0,A.to_zero,centre]
  have qs:∀ᶠ b in 𝓝 (0:X),ContMDiffAt 𝓘(ℝ,X) STModel ∞ Q b:=by
    filter_upwards [it.eventually A.smooth_to] with b ok
    have u:ContMDiffAt 𝓘(ℝ,X) RModel ∞ T b:=contMDiffAt_iff_contDiffAt.mpr ts.contDiffAt
    have v:ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ i b:=contMDiffAt_iff_contDiffAt.mpr is.contDiffAt
    exact H.flow_smooth.contMDiffAt.comp b (u.prodMk (ok.comp b v))
  have qt:Tendsto Q (𝓝 (0:X)) (𝓝 q):=by simpa only [q0] using qs.self_of_nhds.continuousAt.tendsto
  constructor
  · filter_upwards [qs,qt.eventually B.smooth_read] with b sc rd
    have c:ContDiffAt ℝ ∞ (B.read ∘ Q) b:=contMDiffAt_iff_contDiffAt.mp (rd.comp b sc)
    exact c.snd.fst
  let ins:=fun w:X×ℝ=>(show OriginalGeneratorTubeParameters from (w.2,(w.1.2,0)))
  let f:=fun w:X×ℝ=>A.toPhysical (ins w)
  let Z:=fun w:X×ℝ=>H.flow.eval (T w.1) (f w)
  have ins0:ins (0:X×ℝ)=0:=rfl
  have ic:Continuous ins:=continuous_snd.prodMk (continuous_fst.snd.prodMk continuous_const)
  have IT:Tendsto ins (𝓝 (0:X×ℝ)) (𝓝 0):=ic.tendsto _
  have fc:ContinuousAt f 0:=(show ContinuousAt A.toPhysical (ins (0:X×ℝ)) from A.to_regular.continuousAt).comp ic.continuousAt
  have Z0:Z (0:X×ℝ)=q:=by change H.flow.eval (s₀+0) (A.toPhysical (ins (0:X×ℝ)))=q;rw [ins0,A.to_zero,add_zero,centre]
  have term:ContinuousAt (fun w:X×ℝ=>(T w.1,f w)) 0:=(ts.continuous.comp continuous_fst).continuousAt.prodMk fc
  have zc:ContinuousAt Z (0:X×ℝ):=(show Continuous φ from H.flow_smooth.continuous).continuousAt.tendsto.comp term.tendsto
  have zt:Tendsto Z (𝓝 (0:X×ℝ)) (𝓝 q):=by simpa only [Z0] using zc.tendsto
  obtain ⟨r,rp,whole⟩:=Metric.nhds_basis_ball.mem_iff.mp ((IT.eventually A.native_face).and (zt.eventually (B.open_domain.mem_nhds B.center_mem)))
  refine ⟨r,rp,?_⟩
  intro w hw t ht
  let j:=fun h:ℝ=>A.toPhysical (h,(w.2,0))
  let c:=H.flow.eval (T w) ∘ j
  have inBall {u:ℝ}(h:u∈Ioo (-r) r):(w,u)∈ball (0:X×ℝ) r:=by
    change max (dist w 0) (dist u 0)<r;exact max_lt_iff.mpr ⟨hw,by rwa [Real.dist_eq,sub_zero,abs_lt]⟩
  have localData {u:ℝ}(h:u∈Ioo (-r) r):c u∈B.domain ∧ c u∈H.HplusClosed ∧
      MDifferentiableAt RModel STModel c u ∧ H.g (c u) (velocity c u) (velocity c u)=0:=by
    obtain ⟨face,dom⟩:=whole (inBall h)
    have line:MDifferentiableAt RModel STModel j u ∧ velocity j u≠0 ∧ H.g (j u) (velocity j u) (velocity j u)=0:=face.2.2 rfl
    have md:MDifferentiableAt STModel STModel (H.flow.eval (T w)) (j u):=(H.metric_stationary (T w)).1.contMDiffAt.mdifferentiableAt (by simp)
    have vel:velocity c u=mfderiv STModel STModel (H.flow.eval (T w)) (j u) (velocity j u):=by
      unfold velocity;rw [show c=H.flow.eval (T w) ∘ j from rfl,mfderiv_comp u md line.1];rfl
    refine ⟨dom,H.actual_Hplus_closed_stationary (T w) (face.2.1.mpr rfl),md.comp u line.1,?_⟩
    rw [vel];exact ((H.metric_stationary (T w)).2 (j u) (velocity j u) (velocity j u)).symm.trans line.2.2
  have step(a b:ℝ)(ha:a∈Ioo (-r) r)(hb:b∈Ioo (-r) r)(ab:a≤b):(B.read (c b)).2.1=(B.read (c a)).2.1:=by
    have cut {u:ℝ}(h:u∈Icc a b):u∈Ioo (-r) r:=⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
    apply B.angular_constant a b ab c
    · exact fun _ hu=>(localData (cut hu)).2.2.1.continuousAt.continuousWithinAt
    · exact fun _ hu=>(localData (cut hu)).1
    · exact fun _ hu=>(localData (cut hu)).2.1
    · exact fun _ hu=>(localData (cut (Ioo_subset_Icc_self hu))).2.2
  have hz:(0:ℝ)∈Ioo (-r) r:=⟨neg_lt_zero.mpr rp,rp⟩
  rcases le_total 0 t with a|a
  · exact step 0 t hz ht a
  · exact (step t 0 ht hz a).symm
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_same_actual_stationary_motion_in_arbitrary_ordinary_rooms_has_one_jointly_smooth_angular_readout_on_a_uniform_box_independent_of_all_true_source_generator_times
