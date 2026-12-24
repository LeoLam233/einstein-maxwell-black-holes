import TOD6_OTHER_END_ACTUAL_ONE_ORIGINAL_CHART_CAN_BE_CHOSEN_FOR_EACH_COMPACT_INCOMING_LABEL_BEFORE_ALL_OFFSETS_SO_ITS_ENTIRE_RADIAL_INTERVAL_HAS_A_SHARED_POINTWISE_PRICE_INSIDE_THE_SAME_CHART
import TOD6_OTHER_END_ACTUAL_IN_ONE_ACTUAL_HORIZON_GRAPH_ROOM_ALL_NEARBY_INCOMING_MARKED_ORBITS_PAY_THE_FULL_RADIAL_STRIP_WITH_ORIGINAL_FLIGHT_VALUES_PARALLEL_VECTORS_AND_TRUE_CURVATURE_AT_EVERY_RADIUS_R2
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

theorem ClassificationInput.other_end_actual_one_of_finitely_many_true_graph_charts_works_on_an_open_neighborhood_of_each_incoming_mark_for_all_radial_flights_and_extra_native_jet_data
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
    (Q:P→(ℝ×ℝ)×P→Prop) (hQ:∀ x:P,∀ᶠ z:(ℝ×ℝ)×P in 𝓝 (0,x),Q x z) :
    ∃ (V:P→Set M) (B:∀ x:P,H.ActualHorizonGraphBox (b x) (V x)) (I:Finset P) (δ:ℝ),0<δ ∧
      ∀ y:P,∃ x∈I,∃ U∈𝓝 y,∀ u∈U,∀ a:ℝ×ℝ,‖a‖<δ → Q x (a,u) ∧
        H.OwnsClosedPhysicalRadialStripAt (b x) ((extChartAt STModel (b x)) (b x)) (B x).L
          (b u) (a.1 • U₀ u+a.2 • W u) (k u) := by
  classical
  choose V B r hr T hT hRun using H.other_end_actual_original_horizon_frame_owns_a_whole_open_product_of_true_radial_strips_with_native_speed_curvature
    b hb k U₀ W hH hSlots hRead γ hγ
  have localQ(x:P):∃ d:ℝ,0<d ∧ ∃ S:Set P,IsOpen S ∧ x∈S ∧
      ∀ u∈S,∀ a:ℝ×ℝ,‖a‖<d → Q x (a,u) ∧ u∈T x ∧ ‖a‖<r x:=by
    obtain ⟨A,hA,K,hK,hAK⟩:=mem_nhds_prod_iff.mp (hQ x)
    obtain ⟨e,he,heA⟩:=Metric.mem_nhds_iff.mp hA
    refine ⟨min e (r x),lt_min he (hr x),interior K ∩ interior (T x),isOpen_interior.inter isOpen_interior,
      ⟨mem_interior_iff_mem_nhds.mpr hK,mem_interior_iff_mem_nhds.mpr (hT x)⟩,?_⟩
    intro u hu a h
    have hball:a∈ball (0:ℝ×ℝ) e:=by simpa only [Metric.mem_ball,dist_zero_right] using h.trans_le (min_le_left _ _)
    exact ⟨hAK ⟨heA hball,interior_subset hu.1⟩,interior_subset hu.2,h.trans_le (min_le_right _ _)⟩
  choose d hd S hSo hS h using localQ
  have hCover:(univ:Set P)⊆⋃ x:P,S x:=fun x _ => mem_iUnion.mpr ⟨x,hS x⟩
  obtain ⟨I,hI⟩:=isCompact_univ.elim_finite_subcover S hSo hCover
  have mem(y:P):∃ x∈I,y∈S x:=by
    obtain ⟨x,hx⟩:=mem_iUnion.mp (hI (mem_univ y))
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact ⟨x,i,hi⟩
  have hNE:I.Nonempty:=by
    obtain ⟨x,hx,_⟩:=mem (Classical.choice (inferInstance:Nonempty P))
    exact ⟨x,hx⟩
  let δ:=I.inf' hNE d
  refine ⟨V,B,I,δ,(Finset.lt_inf'_iff _).mpr (fun x _ => hd x),?_⟩
  intro y
  obtain ⟨x,hx,hy⟩:=mem y
  refine ⟨x,hx,S x,(hSo x).mem_nhds hy,?_⟩
  intro u hu a ha
  obtain ⟨hQ',ht,hr'⟩:=h x u hu a (ha.trans_le (Finset.inf'_le d hx))
  exact ⟨hQ',hRun x a hr' u ht⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_of_finitely_many_true_graph_charts_works_on_an_open_neighborhood_of_each_incoming_mark_for_all_radial_flights_and_extra_native_jet_data
