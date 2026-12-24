import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
import DOC_STATIONARY_CLOCK_R2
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

theorem the_actual_whole_stationary_clock_with_its_true_positive_fiber_derivative_and_its_actual_full_range_has_a_unique_jointly_smooth_global_inverse_in_every_open_original_screen_label_chart
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A:Set E) (ao:IsOpen A) (O:Set (E×ℝ)) (oo:IsOpen O) (U:E×ℝ→ℝ)
    (reg:∀z∈O,ContDiffAt ℝ ∞ U z) (positive:∀z∈O,0<fderiv ℝ U z (0,1))
    (inject:∀y∈A,InjOn (fun r:ℝ=>U (y,r)) {r|(y,r)∈O})
    (onto:∀y∈A,∀u:ℝ,∃r:ℝ,(y,r)∈O ∧ U (y,r)=u):
    ∃ R:E×ℝ→ℝ,(∀y∈A,∀u:ℝ,(y,R (y,u))∈O ∧ U (y,R (y,u))=u) ∧
      (∀z∈O,z.1∈A→R (z.1,U z)=z.2) ∧ (∀y∈A,∀u:ℝ,ContDiffAt ℝ ∞ R (y,u)):=by
  classical
  let R:=fun z:E×ℝ=>if h:z.1∈A then Classical.choose (onto z.1 h z.2) else 0
  have spec(y:E)(hy:y∈A)(u:ℝ):(y,R (y,u))∈O ∧ U (y,R (y,u))=u:=by
    simpa only [R,dite_eq_left hy] using Classical.choose_spec (onto y hy u)
  refine ⟨R,spec,?_,?_⟩
  · rintro ⟨y,r⟩ ho ha
    exact inject y ha (spec y ha _).1 ho (spec y ha _).2
  intro y hy u
  let a:=(y,u)
  let r:=R a
  let b:=(a,r)
  let Y:((E×ℝ)×ℝ)→L[ℝ](E×ℝ):=
    ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E×ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (E×ℝ) ℝ)
  let T:((E×ℝ)×ℝ)→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E×ℝ) ℝ)
  let d:=fun w:(E×ℝ)×ℝ=>U (Y w)-T w
  have hr:(y,r)∈O:=(spec y hy u).1
  have uc:ContDiffAt ℝ ∞ U (Y b):=reg _ hr
  have dc:ContDiffAt ℝ ∞ d b:=(uc.comp b Y.contDiff.contDiffAt).sub T.contDiff.contDiffAt
  have dz:d b=0:=sub_eq_zero.mpr (spec y hy u).2
  have D:HasFDerivAt d (((fderiv ℝ U (Y b)).comp Y)-T) b:=
    (((uc.differentiableAt (by simp)).hasFDerivAt.comp b Y.hasFDerivAt).sub T.hasFDerivAt)
  have tr:fderiv ℝ d b (0,1)≠0:=by
    rw [D.fderiv];change fderiv ℝ U (y,r) (0,1)-0≠0
    simpa only [sub_zero] using (positive _ hr).ne'
  obtain ⟨B,br,sm,eq⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
    {w:(E×ℝ)×ℝ|d w=0} a r d dc dz tr (Eventually.of_forall fun _=>Iff.rfl)
  have ct:Tendsto (fun j:E×ℝ=>(j,B j)) (𝓝 a) (𝓝 b):=by
    have v:Tendsto (fun j:E×ℝ=>(j,B j)) (𝓝 a) (𝓝 (a,B a)):=(continuousAt_id.prodMk sm.continuousAt).tendsto
    change Tendsto _ _ (𝓝 (a,r))
    simpa only [br] using v
  have keep:∀ᶠ j:E×ℝ in 𝓝 a,(j.1,B j)∈O:=
    (Y.continuous.continuousAt.tendsto.comp ct).eventually (oo.mem_nhds hr)
  apply sm.congr_of_eventuallyEq
  filter_upwards [ct.eventually eq,keep,continuous_fst.continuousAt.eventually (ao.mem_nhds hy)] with j code valid ha
  have e:U (j.1,B j)=j.2:=sub_eq_zero.mp (code.mpr rfl)
  exact inject j.1 ha (spec j.1 ha j.2).1 valid ((spec j.1 ha j.2).2.trans e.symm)
end
end EMClassification
#print axioms EMClassification.the_actual_whole_stationary_clock_with_its_true_positive_fiber_derivative_and_its_actual_full_range_has_a_unique_jointly_smooth_global_inverse_in_every_open_original_screen_label_chart
