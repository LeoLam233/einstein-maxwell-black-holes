import TOD6_OTHER_END_ACTUAL_THE_SAME_ORIGINAL_PHYSICAL_NULL_SCREEN_AND_ITS_INCOMING_GENERATOR_ARE_JOINTLY_ADMITTED_IN_EVERY_PRESCRIBED_SMALL_AFFINE_LAUNCH_ROOM_R2
import TOD6_OTHER_END_ACTUAL_THE_TIME_DERIVATIVE_OF_THE_GENUINE_MOVING_PHYSICAL_FIRST_DISK_IS_A_MULTIPLE_OF_THE_VERY_SAME_ORIGINAL_PARALLEL_GENERATOR_WITH_NO_CHART_PHASE_REPLACEMENT_R5
import TOD6_OTHER_END_ACTUAL_AN_ACTUAL_ORIGINAL_VISIBLE_HORIZON_ROOM_TESTS_BOTH_RADIAL_CURVATURE_IDENTITIES_ON_THE_SPEED_OF_ITS_OWN_ADMITTED_NULL_SCREEN_GEODESIC_R3
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
/-- The rough compact index need only label native clock curves.
Their original, chart-read frame ODE is the input. A common radius
for the *native physical manifold derivative*, not a chosen affine
Jacobi function, is the output. -/
theorem ClassificationInput.other_end_actual_original_horizon_supplies_the_compact_disk_of_true_time_derivatives_of_its_genuine_frame_screens
    (H:ClassificationInput (M:=M) (S:=S))
    {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (b:P→M) (hb:Continuous b) (k U W:(y:P)→TVec (b y))
    (hH:∀ y, b y∈H.HplusClosed ∧ b y∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y, H.g (b y) (k y) (k y)=0 ∧ H.g (b y) (k y) (H.timeDirection (b y))≠0 ∧
      H.g (b y) (k y) (U y)=0 ∧ H.g (b y) (k y) (W y)=0)
    (hRead:∀ y, ContinuousAt (fun t => chartForward (b y) (b t) (U t)) y ∧
      ContinuousAt (fun t => chartForward (b y) (b t) (W t)) y)
    (γ:P→ℝ→M) (hγ:∀ y, γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ y s∈H.HplusClosed) ∧
      ∀ p:M, b y∈(extChartAt STModel p).source →
        HasDerivAt (fun s => (extChartAt STModel p) (γ y s)) (chartForward p (b y) (k y)) 0)
    (Uₜ Wₜ:(y:P)→(s:ℝ)→TVec (γ y s))
    (h₀:∀ y:P,Uₜ y 0=U y ∧ Wₜ y 0=W y)
    (hODE:∀ y:P,∀ p:M,b y∈(extChartAt STModel p).source →
      let e:=extChartAt STModel p
      let v:=chartForward p (b y) (k y)
      let u:=fun s:ℝ => chartForward p (γ y s) (Uₜ y s)
      let w:=fun s:ℝ => chartForward p (γ y s) (Wₜ y s)
      let A:=chartGamma (coordTensor H.g p) (e (b y)) v
      ∃ d₁ d₂:SpaceTimeModel,∃ cRate₁ cRate₂:ℝ,HasDerivAt u d₁ 0 ∧ HasDerivAt w d₂ 0 ∧
        d₁+A (u 0)=cRate₁ • v ∧ d₂+A (w 0)=cRate₂ • v) :
    let F:=fun (a:ℝ×ℝ) (y:P) (s:ℝ) => H.actualExpBase (γ y s,a.1 • Uₜ y s+a.2 • Wₜ y s)
    let K:=fun (a:ℝ×ℝ) (y:P) => (H.generatorActualTransportEnd ((b y,a.1 • U y+a.2 • W y),k y)).2
    ∃ ε>0,∀ a:ℝ×ℝ,‖a‖<ε → ∀ y:P,MDifferentiableAt RModel STModel (F a y) 0 ∧
      ∃ α:ℝ,mfderiv RModel STModel (F a y) 0 (1:ℝ)=α • K a y := by
  dsimp only
  let F:=fun (a:ℝ×ℝ) (y:P) (s:ℝ) => H.actualExpBase (γ y s,a.1 • Uₜ y s+a.2 • Wₜ y s)
  let K:=fun (a:ℝ×ℝ) (y:P) => (H.generatorActualTransportEnd ((b y,a.1 • U y+a.2 • W y),k y)).2
  let T:Set ((ℝ×ℝ)×P):={z|MDifferentiableAt RModel STModel (F z.1 z.2) 0 ∧
    ∃ α:ℝ,mfderiv RModel STModel (F z.1 z.2) 0 (1:ℝ)=α • K z.1 z.2}
  have hInt (x:P) : ((0:ℝ×ℝ),x)∈interior T := by
    let p:=b x
    let e:=extChartAt STModel p
    let o:=e p
    obtain ⟨V,_,_,⟨D⟩,hZero⟩:=H.original_future_horizon_box_and_zero (hH x).1 (hH x).2
    have hSmooth:=D.original_horizon_physical_rigidity_of_its_own_zero_box hZero
    have hTest:=D.own_original_zero_area_graph_constructs_the_native_radial_clock_family_with_its_actual_speed_tests hZero
    obtain ⟨S₀,_,hz,hLaunch⟩:=hTest
    obtain ⟨A,B,hB,hB₀,hArc⟩:=hLaunch 0 hz
    have hAdm:=H.other_end_actual_whole_original_augmented_screen_frame_enters_every_true_graph_launch_room
      b hb k U W hH hSlots hRead γ hγ x D hSmooth B hB hB₀
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hAdm] with t ht
    let y:=t.2
    let a:=t.1
    let X:=fun x:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b x,x)
    let m:=chartGradient (nullFluxBoxMetric (coordTensor H.g p) o D.L) (horizonActualGraphDefining D.b)
    obtain ⟨q,hq,μ,hμ,hTrue⟩:=ht
    obtain ⟨hA,c,h₀c,hc,hZ⟩:=hArc q hq
    obtain ⟨Z,hZ₀,hPT,_,hNon,hSpeed,_⟩:=hZ μ hμ
    have hInitial : generatorTransportOut p (horizonActualAffinePhase o D.L (c 0),D.L (Z 0))=
      ((b y,a.1 • U y+a.2 • W y),k y) := by
      change Z 0=μ • m (c 0).1 at hZ₀
      rw [hZ₀,h₀c]
      exact hTrue
    have hIn:=other_end_actual_original_augmented_launch_fixes_the_true_affine_position_direction_and_generator
      p o D.L (c 0) (Z 0) (b y) (a.1 • U y+a.2 • W y) (k y) (hc 0 ⟨le_rfl,zero_le_one⟩).1 hInitial
    have hMain := (hγ y).1
    have hInit : generatorTransportOut p (horizonActualAffinePhase o D.L (c 0),D.L (Z 0))=
      ((γ y 0,a.1 • Uₜ y 0+a.2 • Wₜ y 0),k y) := by rw [hMain,(h₀ y).1,(h₀ y).2];exact hInitial
    obtain ⟨d₁,d₂,cRate₁,cRate₂,hu,hw,hDu,hDw⟩:=hODE y p hIn.1
    have hBase := (hγ y).2.2.2 p hIn.1
    have hKv : chartForward p (γ y 0) (k y)=chartForward p (b y) (k y) :=
      congrArg (fun q:M => chartForward p q ((k y):SpaceTimeModel)) hMain
    have hPlace : (extChartAt STModel p) (γ y 0)=(extChartAt STModel p) (b y) := congrArg (extChartAt STModel p) hMain
    have hPaid:=H.other_end_actual_native_screen_clock_is_the_genuine_manifold_derivative_against_its_own_transported_K
      p o (X 0) D.L (γ y) (hγ y).2.1 (Uₜ y) (Wₜ y) (k y) a.1 a.2 d₁ d₂ cRate₁ cRate₂ c Z A
      ((congrArg (fun u:GeodesicState => u∈A.domain) h₀c).mpr hA) hc hPT hNon hInit (fun r hr => (hSpeed r hr).1)
      (hBase.congr_deriv hKv.symm) hu hw (by simpa only [hPlace,hKv] using hDu) (by simpa only [hPlace,hKv] using hDw)
    obtain ⟨hDiff,α,hα⟩:=hPaid
    refine ⟨hDiff,α,?_⟩
    change mfderiv RModel STModel (F a y) 0 (1:ℝ)=α • K a y
    change mfderiv RModel STModel (F a y) 0 (1:ℝ)=α • (H.generatorActualTransportEnd
      ((γ y 0,a.1 • Uₜ y 0+a.2 • Wₜ y 0),k y)).2 at hα
    rw [hMain,(h₀ y).1,(h₀ y).2] at hα
    exact hα
  obtain ⟨ε,hε,h⟩:=horizon_generator_compact_frame_common_open_radius (interior T) isOpen_interior hInt
  have hInc : interior T⊆T := interior_subset
  exact ⟨ε,hε,fun a ha y => hInc (h a ha y)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_horizon_supplies_the_compact_disk_of_true_time_derivatives_of_its_genuine_frame_screens
