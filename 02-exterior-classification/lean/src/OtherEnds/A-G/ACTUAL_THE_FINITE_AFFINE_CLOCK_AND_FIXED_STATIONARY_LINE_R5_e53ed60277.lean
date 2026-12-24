import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_NATIVE_METRIC_AND_CLOSED_JACOBIAN_BUFFERS_PAY_EVERY_FINITE_PHYSICAL_TUBE_POINT_OF_THE_REAL_EUCLIDEAN_TERMINAL_TUBE_WITH_ITS_OWN_KAPPA_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_BRANCH_ALL_LIFT_DATA_R3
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

theorem ClassificationInput.other_end_actual_finite_affine_branch_of_a_true_compact_marked_ordinary_tube_is_impossible_from_its_own_closed_atlas_real_DOC_split_stationary_barrier_and_original_intrinsic_metric
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} (γ:P→ℝ→M) (L W:(q:M)→TVec q)
    (E:P→Fin 2→ℝ→SpaceTimeModel) (σ:P→ℝ→P) (f:P→ℝ)
    (hB:H.OwnsEuclideanClosedTerminalTubeAtlas γ L W E) (hG:H.OwnsEuclideanFinitePhysicalMetricData γ L W E σ f)
    (hD:H.OwnsOriginalDOCAtPositiveTubeHeightsAtEveryTime γ L W E) (hS:H.OwnsTrueAllTimeStationaryBarrier γ L W E)
    (z:P) (x:SpaceModel) (hx:H.R<‖x‖) (K T:ℝ) (hK:0≤K) (hT:0<T)
    (hκ:Continuous (fun t:ℝ=>f (σ z t))) (hκ':∀ s≥(0:ℝ),f (σ z s)≤K)
    (hClock:∀ s≥(0:ℝ),horizonGeneratorAffineClock (fun t:ℝ=>f (σ z t)) s≤T):False:=by
  classical
  obtain ⟨B,hB',I,η,d,hη,hd,hAtlas⟩:=hB
  obtain ⟨μ,C,hμ,hC,hPrice⟩:=hG
  obtain ⟨δ,hδ,ξ,hξ,hSide⟩:=hD
  obtain ⟨χ,hχ,hLine,_⟩:=H.horizon_actual_fixed_line_barrier_and_communication x hx
  obtain ⟨ρ,hρ,hBarrier⟩:=hS χ hχ
  let R₀:=min (min η μ) (min ρ (min δ ξ))
  have hm:0<R₀:=lt_min (lt_min hη hμ) (lt_min hρ (lt_min hδ hξ))
  let R:=R₀/2
  have hR:0<R:=half_pos hm
  have hRR:R<R₀:=half_lt_self hm
  have rη:R<η:=hRR.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have rμ:R<μ:=hRR.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have rρ:R<ρ:=hRR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rδ:R<δ:=hRR.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have rξ:R<ξ:=hRR.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  let F:=H.originalOrdinaryEuclideanTerminalMap (γ z) L W (E z)
  let κ:=fun t:ℝ=>f (σ z t)
  let j:=fun i:I=>γ i.val 0
  let W₀:=fun i:I=>B i.val
  let a:=fun q:RealAffineTerminalTubeParameters=>((q.2.1 0,q.2.1 1):ℝ×ℝ)
  have aBound(q:RealAffineTerminalTubeParameters):‖a q‖≤‖q.2.1‖:=original_terminal_hilbert_screen_is_at_least_the_true_native_pair_norm _
  have at'(q:RealAffineTerminalTubeParameters)(hb:‖q.2.1‖≤R)(hr:|q.2.2|≤R):∃ i:I,
      F q∈W₀ i ∧ (∀ᶠ y in 𝓝 q,F y∈(extChartAt STModel (j i)).source) ∧ ContDiffAt ℝ (1+1) ((extChartAt STModel (j i)) ∘ F) q ∧
      ∀ v:RealAffineTerminalTubeParameters,d*‖v‖≤‖fderiv ℝ ((extChartAt STModel (j i)) ∘ F) q v‖:=by
    obtain ⟨i,hi,h⟩:=hAtlas z q (hb.trans_lt rη) (hr.trans_lt rη)
    exact ⟨⟨i,hi⟩,h⟩
  have hCont(q:RealAffineTerminalTubeParameters)(hb:‖q.2.1‖≤R)(hr:|q.2.2|≤R):ContinuousAt F q:=by
    obtain ⟨i,_,hS₀,hC₀,_⟩:=at' q hb hr
    exact (H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives
      (j i) F q 0 0 hS₀ (hC₀.differentiableAt (by norm_num))).1.continuousAt
  have hAbs(q:RealAffineTerminalTubeParameters)(hq:q∈horizonGeneratorPositiveTube HorizonPhysicalScreen R R):|q.2.2|<R:=by
    rw [abs_of_pos hq.2.1];exact hq.2.2
  have hDim:Module.finrank ℝ RealAffineTerminalTubeParameters=Module.finrank ℝ SpaceTimeModel:=
    originalEuclideanTimeFirstTubeRebase.toLinearEquiv.finrank_eq.trans horizon_generator_original_tube_parameters_finrank
  refine H.original_finite_affine_branch_from_physical_slots_and_atlas (ι:=I) x hx κ hκ K T R R C (1/2) (1/2) 2 hK hκ' hT hR hR hClock F
    ?_ ?_ ?_ ?_ hDim (by norm_num) (by norm_num) hC (by norm_num) ?_ j W₀ (fun i=>(hB' i.val).1) (fun i=>(hB' i.val).2) ?_ ?_ d hd ?_
  · intro q hq
    exact (hCont q hq.1 (abs_le.mpr hq.2)).continuousWithinAt
  · intro q hq h0 hIn
    have h:=hSide z q.1 (a q) ((aBound q).trans (hq.trans rδ).le) q.2.2 (by rw [h0,abs_zero];exact hξ)
    have bad:=h.mp hIn
    rw [h0] at bad
    exact (lt_irrefl _) bad
  · intro q hq t he
    have hw:‖(q.2.2,a q)‖<ρ:=by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_lt ((hAbs q hq).trans rρ) ((aBound q).trans_lt (hq.1.trans rρ))
    let A:=fun p:M=>H.g p (H.T p) (H.T p)
    have hl:-(χ/2)<A (F q):=hBarrier (q.2.2,a q) hw z q.1
    have hU:A (F q)= -χ:=(congrArg A he).trans (hLine t)
    linarith
  · intro q hq
    exact (hSide z q.1 (a q) ((aBound q).trans (hq.1.trans rδ).le) q.2.2 ((hAbs q hq).trans rξ)).mpr hq.2.1
  · intro q hq
    exact hPrice z q ⟨hq.1.trans rμ,hq.2.1,hq.2.2.trans rμ⟩
  · intro q hq
    exact hCont q hq.1.le (hAbs q hq).le
  · intro p q hp hq
    obtain ⟨i,_,hS₀,hC₀,_⟩:=at' q hq.1.le (hAbs q hq).le
    exact (other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event F q (j i) p hS₀ hC₀ hp).2
  · intro q hq
    obtain ⟨i,ho,_,_,hJ⟩:=at' q hq.1.le (hAbs q hq).le
    exact ⟨i,ho,hJ⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_finite_affine_branch_of_a_true_compact_marked_ordinary_tube_is_impossible_from_its_own_closed_atlas_real_DOC_split_stationary_barrier_and_original_intrinsic_metric
