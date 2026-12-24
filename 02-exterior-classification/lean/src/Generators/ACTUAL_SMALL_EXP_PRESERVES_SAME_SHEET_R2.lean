import TOD6_HORIZON_GENERATOR_SAME_SHEET_INTRINSIC_UNIT_ARCS
import TOD6_HORIZON_GENERATOR_ACTUAL_INTRINSIC_ARC_CANONICAL_EXP
import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Actual Exp of every sufficiently small true tangent state in
a single original totally geodesic sheet remains in that same sheet. -/
theorem ClassificationInput.original_small_tangent_exponential_stays_on_own_sheet
    (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (U : Set SpaceModel) (hU : IsOpen U) {x : SpaceModel} (hx : x ∈ U) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let G₀ := coordTensor H.g p
    let G := nullFluxBoxMetric G₀ z₀ L
    let O := (extChartAt STModel p).target
    (∀ y ∈ U, z₀+L (X y) ∈ O) →
    ContDiffOn ℝ ∞ b U →
    (∀ y ∈ U, ∀ a d : SpaceModel, ∃ c, fderiv ℝ X y c = immersionSecond G X y a d) →
    (∀ y ∈ U, ∀ v, ContDiffAt ℝ ∞ (geodesicField G) (X y,v)) →
    (∀ y ∈ U, MetricJetAt G₀ (z₀+L (X y)) ∧ (G₀ (z₀+L (X y))).det < 0 ∧
      MetricJetAt G (X y) ∧ ∀ a d, chartB G₀ (z₀+L (X y)) a d = chartB G₀ (z₀+L (X y)) d a) →
    ∃ W : Set (SpaceModel × SpaceModel), IsOpen W ∧ (x,0) ∈ W ∧
      ∀ q ∈ W, ∃ y ∈ U,
        H.actualExpBase (phaseOut p (horizonActualAffinePhase z₀ L (X q.1,fderiv ℝ X q.1 q.2))) =
          (extChartAt STModel p).symm (z₀+L (X y)) := by
  dsimp only
  intro hChart hb hTot hSpray hData
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let G₀ := coordTensor H.g p
  let G := nullFluxBoxMetric G₀ z₀ L
  have hb' (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ b y :=
    (hb y hy).contDiffAt (hU.mem_nhds hy)
  have hV (q : SpaceModel × SpaceModel) (hq : q.1 ∈ U) :
      ContDiffAt ℝ ∞ (horizonActualProjectedGraphSpray G b) q :=
    horizon_actual_projected_graph_spray_smooth_at G b q (hb' q.1 hq)
      (hSpray q.1 hq (fderiv ℝ X q.1 q.2))
  obtain ⟨W,hW,hxW,hArc⟩ := horizon_original_intrinsic_spray_small_unit_arc G b U hU hx hV
  refine ⟨W,hW,hxW,?_⟩
  intro q hq
  obtain ⟨c,hc0,hc⟩ := hArc q hq
  have hc₁ : (c 1).1 ∈ U := (hc 1 ⟨zero_le_one,le_rfl⟩).1
  refine ⟨(c 1).1,hc₁,?_⟩
  have hTang (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      fderiv ℝ (horizonActualGraphDefining b) (X (c t).1)
        (immersionSecond G X (c t).1 (c t).2 (c t).2) = 0 :=
    (horizon_written_graph_tangent_iff_defining_kernel b
      ((hb' _ (hc t ht).1).differentiableAt (by simp)) _).mp
      (hTot _ (hc t ht).1 _ _)
  have h := H.horizon_original_intrinsic_unit_arc_canonical_exp_read p z₀ L b c
    (fun t ht => hChart _ (hc t ht).1)
    (fun t ht => (hb' _ (hc t ht).1).of_le (by simp))
    hTang (fun t ht => (hc t ht).2) (fun t ht => hData _ (hc t ht).1)
  simpa only [hc0] using h

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_small_tangent_exponential_stays_on_own_sheet
