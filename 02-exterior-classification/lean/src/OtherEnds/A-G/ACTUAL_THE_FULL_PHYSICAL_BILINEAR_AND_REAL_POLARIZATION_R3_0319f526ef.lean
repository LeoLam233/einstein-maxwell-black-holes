import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import TOD6_OTHER_END_ACTUAL_A_TRUE_TWO_COMPONENT_LABEL_READING_IS_CONSTANT_ON_EACH_CLOSED_ORIGINAL_PATH_SEGMENT_WHEN_BOTH_INTERIOR_FIRST_VARIATIONS_VANISH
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

theorem a_native_null_foliation_room_with_zero_radical_derivative_of_its_own_quadratic_metric_has_a_full_common_box_on_which_every_physical_bilinear_screen_reading_is_constant_in_the_generator_time
    (G:Cov2) (j:ℝ×(ℝ×ℝ)→SpaceTimeModel)
    (jets:∀ᶠ x in 𝓝 (0:ℝ×(ℝ×ℝ)),MetricJetAt G (j x) ∧ ContDiffAt ℝ (1+1) j x ∧
      (∀u v,chartB G (j x) u v=chartB G (j x) v u) ∧
      (∀v:ℝ×(ℝ×ℝ),fderiv ℝ (fun z=>immersionMetric G j z v v) x (1,0)=0)):
    ∃r>0,∀ b∈ball (0:ℝ×ℝ) r,∀t∈Ioo (-r) r,∀u v:ℝ×(ℝ×ℝ),
      immersionMetric G j (t,b) u v=immersionMetric G j (0,b) u v:=by
  obtain ⟨r,hr,sub⟩:=Metric.nhds_basis_ball.mem_iff.mp jets
  refine ⟨r,hr,?_⟩
  intro b hb t ht
  have data{s:ℝ}(hs:s∈Ioo (-r) r):=(sub (show (s,b)∈ball 0 r from by
    change max (dist s 0) (dist b 0)<r
    apply max_lt_iff.mpr
    exact ⟨by rwa [Real.dist_eq,sub_zero,abs_lt],hb⟩))
  have h0:(0:ℝ)∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  have Q(a:ℝ×(ℝ×ℝ)):immersionMetric G j (t,b) a a=immersionMetric G j (0,b) a a:=by
    let F:=fun u:ℝ=>immersionMetric G j (u,b) a a
    have jd{s:ℝ}(hs:s∈Ioo (-r) r):HasDerivAt F 0 s:=by
      obtain ⟨hg,jc,_,der⟩:=data hs
      have line:HasDerivAt (fun τ:ℝ=>(τ,b)) (1,0) s:=(hasDerivAt_id s).prodMk (hasDerivAt_const s b)
      let M₀:=fun z:ℝ×(ℝ×ℝ)=>immersionMetric G j z a a
      let l:=fun t:ℝ=>(t,b)
      have m:DifferentiableAt ℝ M₀ (s,b):=immersionMetric_diff hg jc a a
      have out:HasFDerivAt M₀ (fderiv ℝ M₀ (s,b)) (l s):=m.hasFDerivAt
      have il:HasDerivAt l (1,0) s:=line
      have step:HasDerivAt (M₀ ∘ l) (fderiv ℝ M₀ (s,b) (1,0)) s:=out.comp_hasDerivAt s il
      have zero:fderiv ℝ M₀ (s,b) (1,0)=0:=der a
      rw [zero] at step
      exact step
    have eq(l h:ℝ)(hl:l∈Ioo (-r) r)(hh:h∈Ioo (-r) r)(lh:l≤h):F h=F l:=by
      have inner(s:ℝ)(si:s∈Icc l h):s∈Ioo (-r) r:=⟨hl.1.trans_le si.1,si.2.trans_lt hh.2⟩
      have pw(s:ℝ)(si:s∈Icc l h):HasDerivAt (fun u:ℝ=>(F u,(0:ℝ))) (0:ℝ×ℝ) s:=(jd (inner s si)).prodMk (hasDerivAt_const s (0:ℝ))
      have ends:=an_original_continuous_two_component_reading_with_zero_differential_only_on_the_open_segment_is_constant_also_at_both_endpoints
        (fun u:ℝ=>(F u,(0:ℝ))) l h lh (fun s hs=>(pw s hs).continuousAt.continuousWithinAt) (fun s hs=>pw s (Ioo_subset_Icc_self hs))
      exact congrArg Prod.fst ends
    rcases le_total 0 t with le|le
    · exact eq 0 t h0 ht le
    · exact (eq t 0 ht h0 le).symm
  intro u v
  have pol(s:ℝ)(hs:s∈Ioo (-r) r):
      immersionMetric G j (s,b) (u+v) (u+v)=immersionMetric G j (s,b) u u +2*immersionMetric G j (s,b) u v +immersionMetric G j (s,b) v v:=by
    simp only [immersionMetric,map_add,add_apply]
    rw [(data hs).2.2.1 (fderiv ℝ j (s,b) v) (fderiv ℝ j (s,b) u)]
    ring
  have h:=Q (u+v)
  rw [pol t ht,pol 0 h0,Q u,Q v] at h
  linarith
end
end EMClassification
#print axioms EMClassification.a_native_null_foliation_room_with_zero_radical_derivative_of_its_own_quadratic_metric_has_a_full_common_box_on_which_every_physical_bilinear_screen_reading_is_constant_in_the_generator_time
