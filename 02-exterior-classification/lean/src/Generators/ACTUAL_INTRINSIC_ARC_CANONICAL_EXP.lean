import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_PHASE_TRUE_GEODESIC_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3
import TOD6_HORIZON_ACTUAL_INTRINSIC_ARC_AMBIENT_LIFT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- In the true affine graph writing every small intrinsic unit
arc lifts to a physical geodesic of the original metric. Its
endpoint is exactly the canonical ambient exponential of the
actual tangent launch. -/
theorem horizon_original_intrinsic_unit_arc_canonical_exp_read
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (q : ℝ → SpaceModel × SpaceModel) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let G₀ := coordTensor H.g p
    let G := nullFluxBoxMetric G₀ z₀ L
    let u := fun t => (X (q t).1,fderiv ℝ X (q t).1 (q t).2)
    let O := (extChartAt STModel p).target
    (∀ t ∈ Icc (0:ℝ) 1, z₀+L (X (q t).1) ∈ O) →
    (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (1+1) b (q t).1) →
    (∀ t ∈ Icc (0:ℝ) 1, fderiv ℝ (horizonActualGraphDefining b) (X (q t).1)
        (immersionSecond G X (q t).1 (q t).2 (q t).2) = 0) →
    (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q (horizonActualProjectedGraphSpray G b (q t)) t) →
    (∀ t ∈ Icc (0:ℝ) 1, MetricJetAt G₀ (z₀+L (X (q t).1)) ∧
      (G₀ (z₀+L (X (q t).1))).det < 0 ∧ MetricJetAt G (X (q t).1) ∧
      ∀ a d, chartB G₀ (z₀+L (X (q t).1)) a d = chartB G₀ (z₀+L (X (q t).1)) d a) →
    H.actualExpBase (phaseOut p (horizonActualAffinePhase z₀ L (u 0))) =
      (extChartAt STModel p).symm (z₀+L (X (q 1).1)) := by
  dsimp only
  intro hO hb hTang hD hData
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let G₀ := coordTensor H.g p
  let G := nullFluxBoxMetric G₀ z₀ L
  let O := (extChartAt STModel p).target
  let u := fun t => (X (q t).1,fderiv ℝ X (q t).1 (q t).2)
  let f := horizonActualAffinePhase z₀ L ∘ u
  have hu : TrueGeodesicArc G ((fun y => z₀+L y) ⁻¹' O) u (Icc 0 1) :=
    horizon_actual_graph_intrinsic_arc_lifts G _ b q hO hb hTang hD
  have hf : TrueGeodesicArc G₀ O f (Icc 0 1) :=
    horizon_actual_affine_phase_true_geodesic G₀ z₀ L O (Icc 0 1) u
      (coordTensor_symm H.g H.lorentz p) hu hData
  have hF : H.Flight 1 (phaseOut p (f 0)) (phaseOut p (f 1)) :=
    ⟨zero_le_one,phaseOut p ∘ f,rfl,rfl,fun t ht => H.geoAt_out (hf t ht).1 (hf t ht).2⟩
  exact congrArg Prod.fst (H.actualExpPhase_eq_of_true_flight hF)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_original_intrinsic_unit_arc_canonical_exp_read