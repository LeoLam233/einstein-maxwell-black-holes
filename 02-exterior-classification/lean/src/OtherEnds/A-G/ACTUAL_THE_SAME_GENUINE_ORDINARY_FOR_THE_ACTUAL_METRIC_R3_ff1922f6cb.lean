import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_CURVATURE_JACOBI_LINE
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD4_HORIZON_ACTUAL_SAME_BOX_SMOOTH_R9
import TOD6_ACTUAL_HORIZON_SAME_BOX_RIGIDITY
import TOD6_ACTUAL_HORIZON_GENERATOR_AFFINE_DETA

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- The curvature identity used in the compact-generator tube holds
on the same original smooth horizon. Its only inputs are the actual
same-box zero area test and the original H; in particular the mixed
Maxwell/Ricci and null second-form conditions are derived here. -/
def OriginalRadialGeneratorChartLaws (D:H.ActualHorizonGraphBox p V) : Prop :=
  ∃ r>0, ∀ x∈ball (0:SpaceModel) r,
    let z := extChartAt STModel p p
    let X := fun u:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
    let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
    let k := chartGradient G (horizonActualGraphDefining D.b)
    let η := horizonGeneratorPulledEta G X k (eAxis 0)
    ContDiffAt ℝ (1+1) X x ∧ ContDiffAt ℝ (1+1) k (X x) ∧
    DifferentiableAt ℝ η x ∧ chartB G (X x) (k (X x)) (k (X x))=0 ∧
    chartB G (X x) (k (X x)) (eAxis 0)=1 ∧
    (∀ a:SpaceModel, normCutPullNabla G X (k ∘ X) x a=η x a • k (X x)) ∧
    (∀ w:SpaceTimeModel, chartB G (X x) (k (X x)) w=0 ↔ ∃ a, fderiv ℝ X x a=w) ∧
    ∀ w:SpaceTimeModel, chartB G (X x) (k (X x)) w=0 →
      ∃ d:ℝ, -chartR G (X x) (k (X x)) w w=d • k (X x)

/-- Obtain recurrence, the tested null hyperplane and radial curvature
invariance, all with the same metric, defining normal, and ordinary chart.
These are the inputs for restricting the actual coupled transport/Jacobi
ODE to the null line, not additional hypotheses on an exterior. -/
theorem other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room
    (D:H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) :
    D.OriginalRadialGeneratorChartLaws := by
  obtain ⟨r₁,hr₁,hb⟩ := D.actual_box_original_horizon_smooth hZero
  obtain ⟨r₂,hr₂,hR⟩ := D.same_box_smooth_local_rigidity hZero isOpen_ball (mem_ball_self hr₁) hb
  obtain ⟨r₃,hr₃,hN⟩ := D.null_of_smooth_on hZero isOpen_ball (mem_ball_self hr₁) hb
  obtain ⟨r₄,hr₄,hW⟩ := D.homogeneous_weak hZero
  let z := extChartAt STModel p p
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun u : SpaceModel => J (D.b u,u)
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let k := chartGradient G (horizonActualGraphDefining D.b)
  have hX : Continuous X := J.continuous.comp (D.lip.continuous.prodMk continuous_id)
  have hX₀ : X 0 = 0 := by
    change J (D.b 0,0) = _
    rw [D.center]
    exact J.map_zero
  obtain ⟨δ,hδ,hXδ⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((isOpen_ball.preimage hX).mem_nhds
      (show X 0 ∈ ball 0 D.R by rw [hX₀]; exact mem_ball_self D.radius_pos))
  let s := min (min r₁ r₂) (min r₃ (min r₄ δ))
  have hs : 0 < s := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (lt_min hr₄ hδ))
  have s₁ : s ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have s₂ : s ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have s₃ : s ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have s₄ : s ≤ r₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have sδ : s ≤ δ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMap (x : SpaceModel) (hx : x ∈ ball 0 s) :
      z + D.L (X x) ∈ (extChartAt STModel p).target :=
    D.written_box _ (ball_subset_closedBall (hXδ (ball_subset_ball sδ hx)))
  have hData := H.actual_horizon_smooth_graph_pregeo_expansion p z D.L D.b isOpen_ball
    (hb.mono (ball_subset_ball s₁)) hMap
    (fun x hx => hN x (ball_subset_ball s₃ hx))
    (fun ψ hψ hS => hW ψ hψ (hS.trans (ball_subset_ball s₄)))
  have hPair (x : SpaceModel) (hx : x ∈ ball 0 s) (u : SpaceTimeModel) :
      chartB G (X x) (k (X x)) u =
        fderiv ℝ (horizonActualGraphDefining D.b) (X x) u := by
    have hm : MetricConnectionAt G (X x) := (hData.data x hx).2.2.2.1
    exact (hm.symm _ _).trans (chartGradient_pair G _ _ u (hData.units x hx).self_of_nhds)
  have hEquiv (x : SpaceModel) (hx : x ∈ ball 0 s) (u : SpaceTimeModel) :
      chartB G (X x) (k (X x)) u = 0 ↔ ∃ w, fderiv ℝ X x w = u := by
    rw [hPair x hx]
    exact (horizon_written_graph_tangent_iff_defining_kernel D.b
      ((hData.data x hx).1.differentiableAt (by norm_num)) u).symm
  let η := horizonGeneratorPulledEta G X k (eAxis 0)
  have hVert (x:SpaceModel) (hx:x∈ball (0:SpaceModel) s) : chartB G (X x) (k (X x)) (eAxis 0)=1 := by
    rw [hPair x hx]
    exact horizon_graph_gradient_defining_vertical_unit D.b x ((hData.data x hx).1.differentiableAt (by norm_num))
  have hrule (x:SpaceModel) (hx:x∈ball (0:SpaceModel) s) (a:SpaceModel) :
      normCutPullNabla G X (k ∘ X) x a=η x a • k (X x) := by
    obtain ⟨hbx,hkx,_,_,_⟩ := hData.data x hx
    have hX' := (J.contDiff.contDiffAt.comp x (hbx.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    exact horizon_generator_pullNabla_is_pulledEta G X k x (eAxis 0) hX' (hkx.differentiableAt (by norm_num))
      (hData.units x hx).self_of_nhds ((hVert x hx).trans_ne one_ne_zero) (fun a => (hEquiv x hx _).mpr ⟨a,rfl⟩)
      (hR x (ball_subset_ball s₂ hx)).2.2.1 a
  refine ⟨s,hs,?_⟩
  intro x hx
  dsimp only
  obtain ⟨hbx,hkx,_,_,_⟩ := hData.data x hx
  have hXX : ContDiffAt ℝ (1+1) X x := J.contDiff.contDiffAt.comp x (hbx.prodMk contDiffAt_id)
  have hη : DifferentiableAt ℝ η x := horizon_generator_pulledEta_differentiable G X k x (eAxis 0)
    (hData.near x hx) hXX hkx ((hVert x hx).trans_ne one_ne_zero)
  refine ⟨hXX,hkx,hη,hN x (ball_subset_ball s₃ hx),hVert x hx,hrule x hx,hEquiv x hx,?_⟩
  intro w hw
  exact horizon_actual_radial_jacobi_curvature_preserves_generator G X (k ∘ X) η (x:=x) (Z:=w) (t:=eAxis 0)
    (hData.near x hx) (hData.units x hx).self_of_nhds hXX (hkx.comp x hXX) hη
    ((isOpen_ball.eventually_mem hx).mono (fun y hy => hrule y hy)) ((hVert x hx).trans_ne one_ne_zero)
    hw (fun w hw => (hEquiv x hx w).mp hw)

end ClassificationInput.ActualHorizonGraphBox

theorem ClassificationInput.other_end_actual_every_visible_ordinary_future_horizon_point_has_an_original_smooth_radial_recurrence_and_curvature_room
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hI:p∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ V:Set M, IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,
      D.OriginalSmoothPhysicalHorizon ∧ D.OriginalRadialGeneratorChartLaws := by
  obtain ⟨V,hV,hpV,⟨D⟩,hZero⟩ := H.original_future_horizon_box_and_zero hp hI
  exact ⟨V,hV,hpV,D,D.original_horizon_physical_rigidity_of_its_own_zero_box hZero,
    D.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room hZero⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_native_generator_chart_recurrence_and_radial_curvature_in_one_original_zero_area_room
#print axioms EMClassification.ClassificationInput.other_end_actual_every_visible_ordinary_future_horizon_point_has_an_original_smooth_radial_recurrence_and_curvature_room
