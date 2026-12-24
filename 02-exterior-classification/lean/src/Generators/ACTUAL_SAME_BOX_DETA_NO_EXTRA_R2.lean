import TOD4_HORIZON_ACTUAL_SAME_BOX_SMOOTH_R9
import TOD6_ACTUAL_HORIZON_SAME_BOX_RIGIDITY
import TOD6_ACTUAL_HORIZON_GENERATOR_AFFINE_DETA

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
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
theorem original_same_box_generator_deta_null_contraction
    (D : H.ActualHorizonGraphBox p V)
    (hZero : ∀ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V → H.actualNullAreaDistribution
        (chronoPast H.g H.timeDirection H.saturatedEnd) φ = 0) :
    ∃ r > 0, ∀ x ∈ ball (0:SpaceModel) r,
      let z := extChartAt STModel p p
      let X := fun u : SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b u,u)
      let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
      let k := chartGradient G (horizonActualGraphDefining D.b)
      let η := horizonGeneratorPulledEta G X k (eAxis 0)
      ∀ l a : SpaceModel, fderiv ℝ X x l = k (X x) →
        fderiv ℝ (fun y => η y a) x l - fderiv ℝ (fun y => η y l) x a = 0 := by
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
  refine ⟨s,hs,?_⟩
  intro x hx
  dsimp only
  intro l a hL
  obtain ⟨hbx,hkx,_,_,_⟩ := hData.data x hx
  apply H.actual_horizon_affine_generator_deta p z D.L X k x l a (eAxis 0) (hMap x hx)
    (hData.near x hx) (J.contDiff.contDiffAt.comp x (hbx.prodMk contDiffAt_id))
    hkx hL (hN x (ball_subset_ball s₃ hx)) (fun u hu => (hEquiv x hx u).mp hu)
  · intro u hu
    obtain ⟨w,hw⟩ := (hEquiv x hx u).mp hu
    rw [← hw]
    exact (hR x (ball_subset_ball s₂ hx)).2.2.2 w
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    obtain ⟨hby,hky,_,_,_⟩ := hData.data y hy
    have hXy := (J.contDiff.contDiffAt.comp y (hby.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    refine ⟨hXy,hky.differentiableAt (by norm_num),(hData.units y hy).self_of_nhds,?_,
      fun w => (hEquiv y hy _).mpr ⟨w,rfl⟩,(hR y (ball_subset_ball s₂ hy)).2.2.1⟩
    rw [hPair y hy,horizon_graph_gradient_defining_vertical_unit D.b y (hby.differentiableAt (by norm_num))]
    exact one_ne_zero

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.original_same_box_generator_deta_null_contraction