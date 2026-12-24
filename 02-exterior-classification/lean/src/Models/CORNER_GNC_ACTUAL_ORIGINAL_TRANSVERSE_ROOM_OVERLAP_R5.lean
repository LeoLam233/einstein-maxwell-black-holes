import TOD2_CORNER_GNC_ACTUAL_COMPLETED_EXP_TO_ORIGINAL_FLIGHT_R5
import TOD2_CORNER_GNC_ACTUAL_OVERLAP_FROM_SAME_PHYSICAL_FLIGHT_R2

/-! Genuine overlap of two completed positive patches. Their real
axis launch must coincide as the same original tangent phase; the
written thickenings themselves need not coincide on the unused side. -/
namespace EMClassification.WedgeEdge
open Set Filter Function GeodesicPath ClassificationInput
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

structure ActualCompletedTransverseRoom (H:ClassificationInput (M:=M) (S:=S))
    (G:Cov2) (O:Set E) where
  p : M
  f : E→E
  positive : Set E
  openO : IsOpen O
  posOpen : IsOpen positive
  posSub : positive⊆O
  smooth : ContDiffOn ℝ ∞ f O
  intoSource : MapsTo f O (extChartAt STModel p).target
  lc : ∀ x∈O,MetricConnectionAt G x
  reg : RegularWrittenMetric G O
  onto : ∀x∈positive,Surjective (fderiv ℝ f x)
  exactPull : ∀x∈positive,∀u v,immersionMetric (coordTensor H.g p) f x u v=chartB G x u v

namespace ActualCompletedTransverseRoom
variable {H:ClassificationInput (M:=M) (S:=S)} {G:Cov2} {O:Set E} {q:E}

def launch (B:ActualCompletedTransverseRoom H G O) (u:GeodesicState) : M×E :=
  phaseOut B.p (stateMap B.f u)

def originalPoint (B:ActualCompletedTransverseRoom H G O) (x:E) : M :=
  (extChartAt STModel B.p).symm (B.f x)

theorem true_unit_arc_stays_in_closure_of_same_positive_room
    (B:ActualCompletedTransverseRoom H G O) (A:ActualChartIVP G O q)
    {u:GeodesicState} (uD:u∈A.domain)
    (h:∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈B.positive) :
    ∀t∈Icc (0:ℝ) 1,(A.unitArc u t).1∈closure B.positive := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with eq|pos
  · subst t
    have Z : (0:ℝ)∈closure (Ioc (0:ℝ) 1) := by
      rw [closure_Ioc (show (0:ℝ)≠1 from zero_ne_one)]
      exact ⟨le_rfl,zero_le_one⟩
    have : NeBot (𝓝[Ioc (0:ℝ) 1] (0:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp Z
    have D := (A.unitArc_true uD 0 ⟨by norm_num,zero_le_one⟩).2
    exact mem_closure_of_tendsto D.continuousAt.fst.continuousWithinAt
      ((show ∀ᶠ s in 𝓝[Ioc (0:ℝ) 1] (0:ℝ),s∈Ioc (0:ℝ) 1 from self_mem_nhdsWithin).mono h)
  · exact subset_closure (h t ⟨pos,ht.2⟩)

theorem true_completed_exp_reads_original_canonical_from_positive_launch
    (B:ActualCompletedTransverseRoom H G O) (A:ActualChartIVP G O q)
    {u:GeodesicState} (uD:u∈A.domain)
    (h:∀t∈Ioc (0:ℝ) 1,(A.unitArc u t).1∈B.positive) :
    H.actualExpBase (B.launch u)=B.originalPoint (A.exp u) :=
  (gnc_actual_positive_side_unit_arc_pays_original_flight H B.p A uD B.f
    B.openO B.posOpen B.posSub B.smooth B.intoSource B.lc B.reg B.onto B.exactPull
    (B.true_unit_arc_stays_in_closure_of_same_positive_room A uD h)).2

theorem two_same_physical_completed_transverse_launches_identify_real_open_points
    {G₁ G₂:Cov2} {O₁ O₂:Set E} {p₁ p₂:E}
    (B₁:ActualCompletedTransverseRoom H G₁ O₁) (B₂:ActualCompletedTransverseRoom H G₂ O₂)
    (A₁:ActualChartIVP G₁ O₁ p₁) (A₂:ActualChartIVP G₂ O₂ p₂)
    {u₁ u₂:GeodesicState} (K₁:u₁∈A₁.domain) (K₂:u₂∈A₂.domain)
    (P₁:∀ t∈Ioc (0:ℝ) 1,(A₁.unitArc u₁ t).1∈B₁.positive)
    (P₂:∀ t∈Ioc (0:ℝ) 1,(A₂.unitArc u₂ t).1∈B₂.positive)
    (same:B₁.launch u₁=B₂.launch u₂) :
    B₁.originalPoint (A₁.exp u₁)=B₂.originalPoint (A₂.exp u₂) := by
  rw [←B₁.true_completed_exp_reads_original_canonical_from_positive_launch A₁ K₁ P₁,
    ←B₂.true_completed_exp_reads_original_canonical_from_positive_launch A₂ K₂ P₂,same]

end ActualCompletedTransverseRoom
end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.ActualCompletedTransverseRoom.true_unit_arc_stays_in_closure_of_same_positive_room
#print axioms EMClassification.WedgeEdge.ActualCompletedTransverseRoom.true_completed_exp_reads_original_canonical_from_positive_launch
#print axioms EMClassification.WedgeEdge.ActualCompletedTransverseRoom.two_same_physical_completed_transverse_launches_identify_real_open_points
