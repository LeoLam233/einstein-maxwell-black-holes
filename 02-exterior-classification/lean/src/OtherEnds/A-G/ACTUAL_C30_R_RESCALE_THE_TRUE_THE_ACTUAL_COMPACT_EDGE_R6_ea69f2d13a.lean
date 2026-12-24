import TOD6_OTHER_END_ACTUAL_C30R_THE_BARE_ORIGINAL_ORDINARY_HORIZON_PHASE_CLASS_IS_INHABITED_BY_A_REAL_HORIZON_ARC_AND_OWNS_A_UNIQUE_OBSERVER_NORMALIZED_PHYSICAL_GENERATOR_INDEPENDENT_OF_ANY_SMOOTH_TIME_DIRECTION_R5
import TOD6_OTHER_END_ACTUAL_THE_FULL_COMPACT_FAMILY_OF_PHYSICAL_AUXILIARY_UNIT_NULL_PHASES_CHOOSES_ITS_OWN_SMOOTH_FUTURE_OBSERVER_AND_ONE_BOUNDED_POSITIVE_OBSERVER_CLOCK_R2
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

namespace ClassificationInput
theorem rescaling_the_speed_of_the_actual_ordinary_horizon_germ_by_a_strictly_positive_factor_is_realized_by_the_same_original_arc_with_its_rescaled_clock
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(k:TVec p)(h:H.trueOrientedOrdinaryHorizonVelocity p k)(a:ℝ)(ap:0<a):
    H.trueOrientedOrdinaryHorizonVelocity p (a • k):=by
  obtain ⟨hn,hf,c,c0,cc,stay,coord⟩:=h
  let n:=fun t:ℝ=>a*t
  have ds:HasDerivAt n a (0:ℝ):=by simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul a
  have n0:n 0=0:=mul_zero a
  have nt:Tendsto n (𝓝 0) (𝓝 0):=by simpa only [n0] using ds.continuousAt.tendsto
  refine ⟨?_,?_,c∘n,?_,(show ContinuousAt c (n 0) from n0.symm ▸ cc).comp (f:=n) ds.continuousAt,nt.eventually stay,?_⟩
  · rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,hn];ring
  · rw [map_smul,smul_apply,smul_eq_mul];exact mul_neg_of_pos_of_neg ap hf
  · change c (n 0)=p;rw [n0,c0]
  · let e:=extChartAt STModel p
    have cd:HasDerivAt (e∘c) (chartForward p p k) (n 0):=n0.symm ▸ coord
    change HasDerivAt ((e∘c)∘n) (chartForward p p (a • k)) 0
    exact (cd.scomp 0 ds).congr_deriv ((chartForward p p).map_smul a k).symm
theorem every_compact_component_of_a_true_ordinary_edge_owns_one_smooth_original_spacetime_observer_and_one_unique_generator_mark_chosen_on_its_physical_events_independently_of_all_native_time_charts
    (H:ClassificationInput (M:=M) (S:=S))(C:Set M)(cc:IsCompact C)(ord:C⊆H.Hplus):
    ∃(W:(p:M)→TVec p)(k:(q:C)→TVec q.val),
      (∀q:C,FutureTimelike H.g H.timeDirection q.val (W q.val)) ∧
      (∀p:M,∀z∈(extChartAt STModel p).target,ContDiffAt ℝ ∞ (writtenTime W p) z) ∧
      ∀q:C,H.trueOrientedOrdinaryHorizonVelocity q.val (k q) ∧ H.g q.val (k q) (W q.val)= -1 ∧
        ∀l:TVec q.val,H.trueOrientedOrdinaryHorizonVelocity q.val l→
          k q=horizonObserverNormalize (H.g q.val) l (W q.val) ∧ (H.g q.val l (W q.val)= -1→l=k q):=by
  classical
  obtain ⟨W,wf,ws⟩:=H.horizon_generator_smooth_actual_observer_on_compact cc
  have obs(p:C)(v:TVec p.val)(h:H.trueOrientedOrdinaryHorizonVelocity p.val v):H.g p.val v (W p.val)<0:=by
    have tw:=wf p.val p.property
    obtain ⟨A,ar⟩:=H.lorentz p.val
    have nonpos:=ConverseGlue.actual_same_Lorentz_future_causal_pairing_is_nonpositive (H.g p.val) A ar (H.timeDirection p.val) v (W p.val)
      (H.timelike_direction p.val) h.1.le h.2.1 tw.1.le tw.2
    apply lt_of_le_of_ne nonpos
    intro hz
    have nv:v≠0:=by
      intro v0
      have c:=h.2.1
      rw [v0,map_zero,zero_apply] at c
      exact lt_irrefl _ c
    exact (not_le_of_gt tw.1) (actualLorentz_causalPerp_nonnegative H.g H.lorentz p.val v (W p.val) nv h.1.le hz)
  let v:=fun q:C=>Classical.choose (H.the_original_true_generator_at_every_ordinary_future_horizon_event_is_realized_by_a_native_horizon_arc_and_is_independent_of_the_chosen_local_room q.val (ord q.property))
  have hv(q:C):H.trueOrientedOrdinaryHorizonVelocity q.val (v q):=(Classical.choose_spec (H.the_original_true_generator_at_every_ordinary_future_horizon_event_is_realized_by_a_native_horizon_arc_and_is_independent_of_the_chosen_local_room q.val (ord q.property))).1
  let k:=fun q:C=>horizonObserverNormalize (H.g q.val) (v q) (W q.val)
  refine ⟨W,k,fun q=>wf q.val q.property,ws,?_⟩
  intro q
  obtain ⟨ps,_,_,normal,_⟩:=horizon_observer_normalized_generator_exact (H.g q.val) (v q) (W q.val) (actualMetric_symmetry H.g H.lorentz q.val) (hv q).1 (obs q _ (hv q))
  have good:=H.rescaling_the_speed_of_the_actual_ordinary_horizon_germ_by_a_strictly_positive_factor_is_realized_by_the_same_original_arc_with_its_rescaled_clock q.val (v q) (hv q) _ ps
  refine ⟨good,normal,?_⟩
  intro l hl
  obtain ⟨⟨b,bp,eq⟩,_,_⟩:=H.the_actual_future_null_velocities_of_all_horizon_arcs_through_the_same_ordinary_event_have_a_unique_observer_normalization_and_the_same_true_oriented_affine_phase_class q.val (ord q.property) l (k q) hl good
  have scalar:H.g q.val l (W q.val)= -b:=by
    let G:=H.g q.val
    have lin:G (b • k q)=b • G (k q):=G.map_smul b (k q)
    calc
      H.g q.val l (W q.val)=(b • G (k q)) (W q.val):=(congrArg (fun a:TVec q.val=>G a (W q.val)) eq).trans (congrArg (fun a:TVec q.val→L[ℝ]ℝ=>a (W q.val)) lin)
      _=b*(G (k q) (W q.val)):=rfl
      _= -b:=by rw [show G (k q) (W q.val)= -1 from normal];ring
  constructor
  · have w:(-1:ℝ)/(H.g q.val l (W q.val))=b⁻¹:=by rw [scalar];field_simp
    change k q=((-1:ℝ)/(H.g q.val l (W q.val))) • l
    rw [w]
    let x:SpaceTimeModel:=k q
    let y:SpaceTimeModel:=l
    have ee:y=b • x:=eq
    change x=b⁻¹ • y
    rw [ee,smul_smul,inv_mul_cancel₀ bp.ne',one_smul]
  · intro h
    have b1:b=1:=by linarith
    exact eq.trans ((congrArg (fun r:ℝ=>r • k q) b1).trans (one_smul ℝ (k q)))
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_compact_component_of_a_true_ordinary_edge_owns_one_smooth_original_spacetime_observer_and_one_unique_generator_mark_chosen_on_its_physical_events_independently_of_all_native_time_charts
