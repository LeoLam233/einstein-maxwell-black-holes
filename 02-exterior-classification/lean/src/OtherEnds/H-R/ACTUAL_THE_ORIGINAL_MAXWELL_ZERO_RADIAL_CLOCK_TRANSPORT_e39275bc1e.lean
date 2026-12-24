import TOD6_OTHER_END_ACTUAL_THE_SAME_GENUINE_ORDINARY_HORIZON_ROOM_PAYS_RADICAL_RECURRENCE_AND_RADIAL_JACOBI_CURVATURE_FOR_THE_ACTUAL_METRIC_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_BOX_DETA_NO_EXTRA_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- The second zero-curvature input in the original disk transport:
two radical slots and any sheet tangent give actual zero, not merely
a multiple of the radical. Here Maxwell enters through i_k dη=0. -/
theorem other_end_actual_original_maxwell_zero_area_room_kills_the_two_radical_curvature_slots
    (D:H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ:M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ⊆V → H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0) :
    ∃ r>0, ∀ x∈ball (0:SpaceModel) r,
      let z:=extChartAt STModel p p
      let X:=fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
      let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
      let k:=chartGradient G (horizonActualGraphDefining D.b)
      ∀ t,chartB G (X x) (k (X x)) t=0 → ∀ α β:ℝ,
        chartR G (X x) t (α • k (X x)) (β • k (X x))=0 := by
  obtain ⟨r,hr,hLaw⟩ := D.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room hZero
  obtain ⟨r',hr',hη⟩ := D.original_same_box_generator_deta_null_contraction hZero
  let e:=extChartAt STModel p
  let z:=e p
  let X:=fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
  let O:=(fun w:SpaceTimeModel => z+D.L w) ⁻¹' e.target
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  let k:=chartGradient G (horizonActualGraphDefining D.b)
  let η:=horizonGeneratorPulledEta G X k (eAxis 0)
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage (continuous_const.add D.L.continuous)
  have hX : Continuous X := (fluxBoxFrame 1 (by norm_num)).continuous.comp (D.lip.continuous.prodMk continuous_id)
  have hX₀ : X 0=0 := by change (fluxBoxFrame 1 (by norm_num)) (D.b 0,0)=_;rw [D.center];exact map_zero _
  have h0 : X 0∈O := by change z+D.L (X 0)∈e.target;rw [hX₀,map_zero,add_zero];exact mem_extChartAt_target p
  obtain ⟨δ,hδ,hXδ⟩ := Metric.nhds_basis_ball.mem_iff.mp ((hO.preimage hX).mem_nhds h0)
  let a:=min r (min r' δ)
  have ha : 0<a := lt_min hr (lt_min hr' hδ)
  have h₁ : a≤r := min_le_left _ _
  have h₂ : a≤r' := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : a≤δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ha,?_⟩
  intro x hx
  dsimp only
  intro v hv α β
  have hA := hLaw x (ball_subset_ball h₁ hx)
  have hm : ∀ᶠ w in 𝓝 (X x),MetricConnectionAt G w :=
    (hO.eventually_mem (hXδ (ball_subset_ball h₃ hx))).mono
      (fun w hw => (H.actual_horizon_affine_connection_and_jet p z D.L hw).1)
  obtain ⟨u,hu⟩ := (hA.2.2.2.2.2.2.1 _).mp hv
  obtain ⟨l,hl⟩ := (hA.2.2.2.2.2.2.1 _).mp hA.2.2.2.1
  have hRec : ∀ᶠ y in 𝓝 x, ∀ d,normCutPullNabla G X (k ∘ X) y d=η y d • (k ∘ X) y := by
    filter_upwards [isOpen_ball.eventually_mem (ball_subset_ball h₁ hx)] with y hy
    exact (hLaw y hy).2.2.2.2.2.1
  have hR := horizon_generator_pulled_chartR_is_deta G X (k ∘ X) η x u l hm hA.1
    (hA.2.1.comp x hA.1) hA.2.2.1 hRec
  have hh := hη x (ball_subset_ball h₂ hx) l u hl
  have hη' : fderiv ℝ (fun y => η y l) x u - fderiv ℝ (fun y => η y u) x l = 0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp hh).symm
  change chartR G (X x) (fderiv ℝ X x u) (fderiv ℝ X x l) (k (X x))=
    (fderiv ℝ (fun y => η y l) x u-fderiv ℝ (fun y => η y u) x l) • k (X x) at hR
  rw [hu,hl,hη',zero_smul] at hR
  have hB : chartR G (X x) v (α • k (X x)) (β • k (X x))=
      α • chartR G (X x) v (k (X x)) (β • k (X x)) :=
    (chartR_middle G (X x) v (β • k (X x))).map_smul α (k (X x))
  have hC : chartR G (X x) v (k (X x)) (β • k (X x))=
      β • chartR G (X x) v (k (X x)) (k (X x)) :=
    (chartR_last G (X x) v (k (X x))).map_smul β (k (X x))
  rw [hB,hC,hR,smul_zero,smul_zero]

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_original_maxwell_zero_area_room_kills_the_two_radical_curvature_slots
