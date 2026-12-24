import TOD6_OTHER_END_ACTUAL_A_SINGLE_FIXED_ORIGINAL_HORIZON_GRAPH_CHART_COVERS_THE_GENUINE_FULL_RADIAL_FLIGHTS_OF_EVERY_NEARBY_MARKED_LABEL_BEFORE_RADIUS_IS_CHOSEN_AND_KEEPS_ADDITIONAL_TRUE_LOCAL_JETS_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_EXPONENTIAL_AND_ITS_OWN_TRANSPORTED_NULL_IN_ONE_FIXED_PHYSICAL_CHART_ARE_SMOOTH_FUNCTIONS_OF_THE_OPEN_AMBIENT_MARKED_DATA_AND_READ_BACK_EXACTLY_ON_THE_ORBIT_R3
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1750000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

variable [MeasurableSpace M] [BorelSpace M]

theorem ClassificationInput.other_end_actual_same_finite_horizon_graph_cover_pays_both_original_radial_flights_and_ambient_Jacobi_two_jets_on_whole_native_disks
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (b:P→M) (hb:Continuous b) (k U₀ W:(y:P)→TVec (b y))
    (hH:∀ y, b y∈H.HplusClosed ∧ b y∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y, H.g (b y) (k y) (k y)=0 ∧ H.g (b y) (k y) (H.timeDirection (b y))≠0 ∧
      H.g (b y) (k y) (U₀ y)=0 ∧ H.g (b y) (k y) (W y)=0)
    (hRead:∀ y, ContinuousAt (fun t => chartForward (b y) (b t) (U₀ t)) y ∧
      ContinuousAt (fun t => chartForward (b y) (b t) (W t)) y)
    (γ:P→ℝ→M) (hγ:∀ y, γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ y s∈H.HplusClosed) ∧
      ∀ p:M, b y∈(extChartAt STModel p).source →
        HasDerivAt (fun s => (extChartAt STModel p) (γ y s)) (chartForward p (b y) (k y)) 0)
    (L:(q:M)→TVec q) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hSt:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (b x) 0) x):
    ∃ (V:P→Set M) (B:∀ x:P,H.ActualHorizonGraphBox (b x) (V x)) (I:Finset P) (δ:ℝ),0<δ ∧
      ∀ y:P,∃ x∈I,∃ U∈𝓝 y,∀ u∈U,∀ a:ℝ×ℝ,‖a‖<δ →
        b u∈(extChartAt STModel (b x)).source ∧
        ContDiffAt ℝ (1+1) (H.originalChartFirstRadialPairFromMarkedState (b x))
          (a,writtenOriginalMarkedFrame (γ u) L (E u) (b x) 0) ∧
        H.OwnsClosedPhysicalRadialStripAt (b x) ((extChartAt STModel (b x)) (b x)) (B x).L
          (b u) (a.1 • U₀ u+a.2 • W u) (k u) := by
  let Z:=fun (x u:P) => writtenOriginalMarkedFrame (γ u) L (E u) (b x) 0
  let e:=fun x:P => extChartAt STModel (b x)
  let Q:=fun (x:P) (z:(ℝ×ℝ)×P) => b z.2∈(e x).source ∧
    ContDiffAt ℝ (1+1) (H.originalChartFirstRadialPairFromMarkedState (b x)) (z.1,Z x z.2)
  have hQ(x:P):∀ᶠ z:(ℝ×ℝ)×P in 𝓝 (0,x),Q x z:=by
    let z:((ℝ×ℝ)×P):=(0,x)
    let A:=fun w:(ℝ×ℝ)×P => (w.1,Z x w.2)
    have hS:b x∈(e x).source:=mem_extChartAt_source _
    have ht:(Z x x).1.1∈(e x).target:=by
      change e x (γ x 0)∈(e x).target
      rw [(hγ x).1]
      exact (e x).map_source hS
    have hD:ContDiffAt ℝ (1+1) (H.originalChartFirstRadialPairFromMarkedState (b x)) (A z):=
      (H.other_end_actual_first_radial_pair_is_smooth_in_the_entire_open_written_marked_state_at_each_rest_input (b x) (Z x x) ht).of_le (by simp)
    have hA:ContinuousAt A z:=continuous_fst.continuousAt.prodMk
      (ContinuousAt.comp (f:=Prod.snd) (g:=fun u:P => Z x u) (hSt x) (continuous_snd.continuousAt (x:=z)))
    have hRoom:∀ᶠ z':(ℝ×ℝ)×P in 𝓝 z,b z'.2∈(e x).source:=
      (hb.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (b x)).mem_nhds hS)
    exact hRoom.and (hA.tendsto.eventually (hD.eventually (by norm_num)))
  obtain ⟨V,B,I,δ,hδ,h⟩:=H.other_end_actual_one_of_finitely_many_true_graph_charts_works_on_an_open_neighborhood_of_each_incoming_mark_for_all_radial_flights_and_extra_native_jet_data
    b hb k U₀ W hH hSlots hRead γ hγ Q hQ
  refine ⟨V,B,I,δ,hδ,?_⟩
  intro y
  obtain ⟨x,hx,U,hU,hh⟩:=h y
  refine ⟨x,hx,U,hU,?_⟩
  intro u hu a ha
  exact ⟨(hh u hu a ha).1.1,(hh u hu a ha).1.2,(hh u hu a ha).2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_finite_horizon_graph_cover_pays_both_original_radial_flights_and_ambient_Jacobi_two_jets_on_whole_native_disks
