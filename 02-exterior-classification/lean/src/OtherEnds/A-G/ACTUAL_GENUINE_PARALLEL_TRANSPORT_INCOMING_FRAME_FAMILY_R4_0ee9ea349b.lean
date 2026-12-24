import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
import TOD6_OTHER_END_ACTUAL_ACTUAL_PHYSICAL_EXPONENTIAL_WITH_MOVING_BASE_AND_DIRECTION_IS_CONTINUOUS_AT_EVERY_ADMITTED_INITIAL_PHASE
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_TRANSPORT_NEAR_REST_FLIGHT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The coupled original transport solver gives one smooth chart reading for
the actual first exponential base and the parallel-transported physical
generator there. The statement includes the full original geodesic flight;
the transported vector is not an extra smoothly varying field assumed later. -/
theorem ClassificationInput.other_end_actual_the_true_parallel_vector_and_first_exp_base_have_one_continuous_joint_germ_for_an_arbitrary_topological_frame_index
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P]
    (b:P→M) (u k:(y:P)→TVec (b y)) (x:P) (p:M)
    (hp:b x∈(extChartAt STModel p).source) (hb:ContinuousAt b x) (hu₀:u x=0)
    (hB:ContinuousAt (fun y => (extChartAt STModel p) (b y)) x)
    (hU:ContinuousAt (fun y => chartForward p (b y) (u y)) x)
    (hK:ContinuousAt (fun y => chartForward p (b y) (k y)) x) :
    let c := fun y:P => H.actualExpBase (b y,u y)
    let d := fun y:P => ((b y,u y),k y)
    (∀ᶠ y in 𝓝 x, H.GeneratorTransportFlight (d y) (H.generatorActualTransportEnd (d y)) ∧
      (H.generatorActualTransportEnd (d y)).1=H.actualExpPhase (b y,u y) ∧ c y∈(extChartAt STModel p).source) ∧
    ContinuousAt c x ∧ ContinuousAt (fun y => ((extChartAt STModel p) (c y),
      chartForward p (c y) (H.generatorActualTransportEnd (d y)).2)) x := by
  dsimp only
  let e := extChartAt STModel p
  let o := e (b x)
  let K := chartForward p (b x) (k x)
  let d := fun y:P => ((b y,u y),k y)
  let q := fun y:P => generatorTransportIn p (d y)
  have hq : ContinuousAt q x := (hB.prodMk hU).prodMk hK
  have hq0 : q x=((o,0),K) := by
    change ((o,chartForward p (b x) (u x)),K)=_
    rw [hu₀,map_zero]
  obtain ⟨U,hOpen,h0,F,hSmooth,_,hSolve⟩ := generator_augmented_actual_unit_endpoint_smooth H.g H.g_smooth H.lorentz p (e.map_source hp) K
  have hUx : q x∈U := by rwa [hq0]
  have hC : ContinuousAt (F ∘ q) x := (hSmooth (q x) hUx).continuousAt.comp (f:=q) hq
  have hFull : ∀ᶠ y in 𝓝 x, H.GeneratorTransportFlight (d y) (H.generatorActualTransportEnd (d y)) ∧
      (H.generatorActualTransportEnd (d y)).1=H.actualExpPhase (b y,u y) ∧
      generatorTransportIn p (H.generatorActualTransportEnd (d y))=F (q y) := by
    filter_upwards [hb.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp),
      hq.preimage_mem_nhds (hOpen.mem_nhds hUx)] with y hy hq'
    obtain ⟨c,hc0,hc1,hD⟩ := hSolve (q y) hq'
    have hout : generatorTransportOut p (q y)=d y := generator_transport_out_in p hy
    have hTrue : H.GeneratorTransportFlight (d y) (generatorTransportOut p (F (q y))) := by
      refine ⟨generatorTransportOut p ∘ c,(congrArg (generatorTransportOut p) hc0).trans hout,congrArg _ hc1,?_⟩
      intro t ht
      exact H.generator_transportAt_of_true_written p (hD t ht).1 (hD t ht).2
    have hCan := H.generatorActualTransportEnd_eq hTrue
    have h1 := (hD 1 (by norm_num)).1
    rw [hc1] at h1
    have hr := generator_transport_in_out p (F (q y)) h1
    exact ⟨hCan.symm ▸ hTrue,H.generatorActualTransportEnd_preserves_actual_geodesic_phase ⟨_,hTrue⟩,
      (congrArg (generatorTransportIn p) hCan).trans hr⟩
  obtain ⟨A⟩:=actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target (isOpen_extChartAt_target p) (Subset.refl _) o (e.map_source hp)
  have h0A : phaseIn p (b x,u x)∈A.domain := by
    change (e (b x),chartForward p (b x) (u x))∈A.domain
    rw [hu₀,(chartForward p (b x)).map_zero]
    exact A.domain_mem
  have hSrc:=H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    b u x p hp hb hU A h0A
  let c:=fun y:P => H.actualExpBase (b y,u y)
  have hJ : ContinuousAt (fun y:P => (e (c y),chartForward p (c y) (H.generatorActualTransportEnd (d y)).2)) x := by
    have hCJ := hC.fst.fst.prodMk hC.snd
    apply hCJ.congr_of_eventuallyEq
    filter_upwards [hFull] with y hy
    have he := congrArg (fun z:GeneratorTransportState => (z.1.1,z.2)) hy.2.2
    have hx : (H.generatorActualTransportEnd (d y)).1.1=H.actualExpBase (b y,u y) := congrArg Prod.fst hy.2.1
    change (e (H.generatorActualTransportEnd (d y)).1.1,
      chartForward p (H.generatorActualTransportEnd (d y)).1.1 (H.generatorActualTransportEnd (d y)).2)=_ at he
    rw [hx] at he
    exact he
  have hh : c x∈e.source:=hSrc.self_of_nhds.1
  have hi:= (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hh))
  have hc:ContinuousAt c x:= (hi.comp (f:=fun y:P => e (c y)) hJ.fst).congr_of_eventuallyEq
    (hSrc.mono (fun y hy => (e.left_inv hy.1).symm))
  exact ⟨(hFull.and hSrc).mono (fun y hy => ⟨hy.1.1,hy.1.2.1,hy.2.1⟩),hc,hJ⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_true_parallel_vector_and_first_exp_base_have_one_continuous_joint_germ_for_an_arbitrary_topological_frame_index
