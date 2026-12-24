import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ORDINARY_MARKED_GENERATOR_PRODUCES_A_SINGLE_RADIAL_FLIGHT_BOX_FOR_AN_OPEN_INTERVAL_OF_ITS_OWN_PHYSICAL_CLOCK_AND_ALL_SMALL_TRUE_SCREEN_LAUNCHES_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_FIRST_EXPONENTIAL_AND_ITS_PARALLEL_RADIAL_VECTOR_HAVE_NATIVE_TWO_JETS_ON_EVERY_CLOSED_SMALL_RADIAL_STRIP_FROM_THE_SAME_ALL_TIME_MARKED_ORBIT_R3
import TOD6_OTHER_END_ACTUAL_THE_CENTRAL_COVARIANT_TIME_DERIVATIVE_OF_THE_TRUE_RADIAL_PARALLEL_VECTOR_IS_THE_ACTUAL_OBSERVER_NONAFFINITY_OF_THE_VERY_SAME_ORIGINAL_GENERATOR_R2
import TOD6_OTHER_END_ACTUAL_A_REAL_ORDINARY_MARKED_GENERATOR_NEEDS_NO_COMPACTNESS_OF_THE_TIME_AXIS_TO_GET_A_SMALL_RADIAL_DISK_OF_TRUE_TIME_DERIVATIVES_ON_EVERY_RAY_AT_ONCE_R2
import TOD6_OTHER_END_ACTUAL_THE_TRUE_PHYSICAL_RADICAL_CLOCK_OF_A_MOVING_FIRST_DISK_GIVES_THE_LONGITUDINAL_WRITTEN_COLUMN_USED_BY_THE_NATIVE_RADIAL_COMMUTATOR_AT_EVERY_RADIUS_R3
import TOD6_OTHER_END_ACTUAL_THE_NATIVE_LONGITUDINAL_KAPPA_ALONG_EVERY_CLOSED_RADIAL_FIRST_DISK_FOLLOWS_FROM_THE_PHYSICAL_SPEED_CURVATURE_AND_RADICAL_CLOCK
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable [MeasurableSpace M] [BorelSpace M]

/-- The radius, chart, closed original geodesics, their curvature and the
longitudinal Jacobi/radial law are *outputs* of the original horizon and
marked ODE. The source supplies neither a commutator, a radial kappa field,
nor a common coordinate extension of the generator. -/
theorem ClassificationInput.other_end_actual_real_radial_parallel_null_vector_has_the_identical_central_clock_rate_on_an_original_ordinary_physical_screen_disk
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ)
    (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (lam:(q:M)→TVec q→L[ℝ]ℝ)
    (hH:∀ t:ℝ,γ t∈H.HplusClosed ∧ γ t∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hS:∀ t:ℝ,let q:=γ t
      H.g q (L q) (L q)=0 ∧ H.g q (L q) (H.timeDirection q)≠0 ∧ H.g q (L q) (E 0 t)=0 ∧ H.g q (L q) (E 1 t)=0)
    (hJ:∀ t:ℝ,∀ p:M,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let p:=γ 0
    let e:=extChartAt STModel p
    let o:=e p
    let k:=chartForward p p (L p)
    let κ:= -(horizonGeneratorCovectorDerivative (coordTensor H.g p) (horizonFrameWrittenCovector lam p) o k k)
    ∃ (V:Set M) (D:H.ActualHorizonGraphBox p V) (δ:ℝ),0<δ ∧ ∀ a:ℝ×ℝ,‖a‖<δ →
      let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
      let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
      let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
      let j:=fun q:ℝ×ℝ => D.L.symm (e (F q)-o)
      let Y:=fun q:ℝ×ℝ => D.L.symm (chartForward p (F q) (K q))
      let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
      ∀ r∈Icc (0:ℝ) 1,F (0,r)∈e.source ∧ normCutPullNabla G j Y (0,r) (1,0)=κ • Y (0,r) := by
  let p:=γ 0
  let e:=extChartAt STModel p
  let o:=e p
  let k:=chartForward p p (L p)
  let Z:=writtenOriginalMarkedFrame γ L E p
  let C:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
  let κ:= -(horizonGeneratorCovectorDerivative (coordTensor H.g p) (horizonFrameWrittenCovector lam p) o k k)
  have hp:p∈e.source:=mem_extChartAt_source _
  obtain ⟨V,D,ε,hε,U,hU,hStrip⟩:=H.other_end_actual_true_marked_orbit_has_the_same_radial_launch_box_for_a_whole_interval_of_its_physical_time γ hγ L E lam 0 hH hS hJ
  obtain ⟨η,hη,hJets⟩:=H.other_end_actual_pair_of_closed_radial_two_jets_comes_from_the_true_marked_orbit_and_physical_transport γ hγ L E lam p 0 hp (fun t => hJ t p)
  obtain ⟨τ,hτ,hTime⟩:=H.other_end_actual_real_ordinary_clock_is_radial_at_every_scaled_launch_from_its_marked_equation γ hγ L E lam hH (hS 0) (fun j hj => (hJ 0 j hj).1)
  refine ⟨V,D,min ε (min η τ),lt_min hε (lt_min hη hτ),?_⟩
  intro a ha
  have h₁:‖a‖<ε:=ha.trans_le (min_le_left _ _)
  have h₂:‖a‖<η:=ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₃:‖a‖<τ:=ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let w:=fun t:ℝ => a.1 • E 0 t+a.2 • E 1 t
  let F:=fun q:ℝ×ℝ => H.actualExpBase (γ q.1,q.2 • w q.1)
  let K:=fun q:ℝ×ℝ => (H.generatorActualTransportEnd ((γ q.1,q.2 • w q.1),L (γ q.1))).2
  let j:=fun q:ℝ×ℝ => D.L.symm (e (F q)-o)
  let Y:=fun q:ℝ×ℝ => D.L.symm (chartForward p (F q) (K q))
  let G:=nullFluxBoxMetric (coordTensor H.g p) o D.L
  let O:=(fun x:SpaceTimeModel => o+D.L x) ⁻¹' e.target
  have hE (t r:ℝ):(r • a).1 • E 0 t+(r • a).2 • E 1 t=r • w t:=by
    change (r*a.1) • E 0 t+(r*a.2) • E 1 t=r • (a.1 • E 0 t+a.2 • E 1 t)
    rw [smul_add,smul_smul,smul_smul]
  have hAt (r:ℝ) (hr:r∈Icc (0:ℝ) 1) : ContDiffAt ℝ (1+1) j (0,r) ∧ ContDiffAt ℝ (1+1) Y (0,r):=by
    obtain ⟨hx,hv⟩:=hJets a h₂ r hr
    have hX:ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => e (F q)) (0,r):=by dsimp only at hx;simp only [hE] at hx;exact hx
    let read:=fun (l:ℝ×ℝ→SpaceTimeModel) (q:ℝ×ℝ) => chartForward p (H.actualExpBase (γ q.1,l q)) (H.generatorActualTransportEnd ((γ q.1,l q),L (γ q.1))).2
    let left:=fun q:ℝ×ℝ => (q.2 • a).1 • E 0 q.1+(q.2 • a).2 • E 1 q.1
    let right:=fun q:ℝ×ℝ => q.2 • w q.1
    have hL:ContDiffAt ℝ (1+1) (read left) (0,r):=hv
    have hEq:left=right:=funext (fun q => hE q.1 q.2)
    have hV:ContDiffAt ℝ (1+1) (fun q:ℝ×ℝ => chartForward p (F q) (K q)) (0,r):=(congrArg (fun l => ContDiffAt ℝ (1+1) (read l) (0,r)) hEq).mp hL
    exact ⟨D.L.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (f:=fun q:ℝ×ℝ => e (F q)-o) (0,r) (hX.sub contDiffAt_const),
      D.L.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (f:=fun q:ℝ×ℝ => chartForward p (F q) (K q)) (0,r) hV⟩
  obtain ⟨c₀,V₀,hc₀,_,hOriginal⟩:=hStrip a h₁ 0 (mem_of_mem_nhds hU)
  have hSource (r:ℝ) (hr:r∈Icc (0:ℝ) 1):F (0,r)∈e.source:=(hOriginal r hr).2.2.1
  have hO (r:ℝ) (hr:r∈Icc (0:ℝ) 1):j (0,r)∈O:=(congrArg (fun x:SpaceTimeModel => x∈O) (hOriginal r hr).1).mp (hc₀ r hr).1
  have hOpen:IsOpen O:=(isOpen_extChartAt_target p).preimage (continuous_const.add D.L.continuous)
  have hG (r:ℝ) (hr:r∈Icc (0:ℝ) 1):∀ᶠ u:SpaceTimeModel in 𝓝 (j (0,r)),MetricConnectionAt G u:=by
    filter_upwards [hOpen.mem_nhds (hO r hr)] with u hu
    exact (H.actual_horizon_affine_connection_and_jet p o D.L hu).1
  have hRead:∀ᶠ t:ℝ in 𝓝 0,∃ c:ℝ→GeodesicState,∃ V:ℝ→SpaceTimeModel,TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧ ParallelAlong G c V ∧
      ∀ r∈Icc (0:ℝ) 1,(c r).1=j (t,r) ∧ V r=Y (t,r) ∧ ∀ α β:ℝ,chartR G (c r).1 (c r).2 (α • V r) (β • V r)=0:=by
    filter_upwards [hU] with t ht
    obtain ⟨c,V,hc,hV,h⟩:=hStrip a h₁ t ht
    exact ⟨c,V,hc,hV,fun r hr => ⟨(h r hr).1,(h r hr).2.1,(h r hr).2.2.2⟩⟩
  have hClock (r:ℝ) (hr:r∈Icc (0:ℝ) 1):∃ b:ℝ,fderiv ℝ j (0,r) (1,0)=b • Y (0,r):=by
    obtain ⟨hDF,b,heq⟩:=hTime a h₃ r hr
    exact ⟨b,other_end_actual_written_affine_radial_clock_at_any_radius_is_the_same_multiple_of_its_physical_parallel_null_vector p o D.L F K 0 r b (hSource r hr) hDF heq ((hAt r hr).1.differentiableAt (by norm_num))⟩
  let d:=(C (Z 0)).1.2
  have hD:HasDerivAt Z (C (Z 0)) 0:=(hJ 0 p hp).1
  let fst₁:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
  let fst₂:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
  let snd₂:=ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel
  have hV0:HasDerivAt (fun t:ℝ => e (γ t)) k 0:=(fst₂.comp fst₁).hasFDerivAt.comp_hasDerivAt 0 hD
  have hD0:HasDerivAt (fun t:ℝ => chartForward p (γ t) (L (γ t))) d 0:=(snd₂.comp fst₁).hasFDerivAt.comp_hasDerivAt 0 hD
  have hRate:d+chartGamma (coordTensor H.g p) o k k=κ • k:=sub_add_cancel _ _
  have hZero:=H.other_end_actual_original_radial_commutator_initial_value_uses_only_the_genuine_physical_clock_rate_of_the_same_generator
    p o D.L γ (fun t => L (γ t)) w κ d hp hV0 hD0 hRate
    ((hAt 0 ⟨le_rfl,zero_le_one⟩).1.differentiableAt (by norm_num)) ((hAt 0 ⟨le_rfl,zero_le_one⟩).2.differentiableAt (by norm_num))
  have hk:=other_end_actual_true_radial_speed_curvature_and_native_radical_clock_force_the_same_central_kappa_on_the_entire_disk
    G (O:=O) j Y 0 κ hG (fun r hr => (hAt r hr).1) (fun r hr => (hAt r hr).2) hRead hClock hZero
  exact fun r hr => ⟨hSource r hr,hk r hr⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_real_radial_parallel_null_vector_has_the_identical_central_clock_rate_on_an_original_ordinary_physical_screen_disk
