import C30RSeatHorizontalFirstJets
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- A measured lapse of the original stationary clock on its own section, as
needed by the physical maximal-graph construction, pays the strict projective
gap on *every* subsequent chart of the canonical ADM-retimed input. -/
theorem c30rTrueOriginalLapsePaysEveryRetimedBaseGap
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : C30RBase H→H.actualOutsideOpen)
    (sec : ∀ p,H.actualOrbitProjection (σ p)=p) (n : (p:C30RBase H)→TVec (σ p).1)
    (unit : ∀ p,H.g (σ p).1 (n p) (n p)= -1)
    (measured : ∀ p,-H.g (σ p).1 (D.a⁻¹ • H.T (σ p).1) (n p)∈Ioo (0:ℝ) 1) :
    let K := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
    ∀ (η:ℝ) (B:RestActualOriginalPhysicalEndReceipt K η) (p:C30RBase K),c30rOldKillingNormAtBase B p<1 := by
  intro K η B p
  let z := c30rBaseOrigin K p
  let y := c30rSourceRoom B p z
  have here : y∈K.outside := by
    letI : ChartedSpace SpaceModel (C30RBase K) := K.actualOrbitChartedSpace
    exact (B.product ((actualAxisRepack z).1,(extChartAt CutModel p).symm (actualAxisRepack z).2)).property
  have oo : K.outside=H.outside :=
    kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H D.a⁻¹ (inv_pos.mpr D.a0) H.R
  have strict := (kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC
    H D σ sec n unit measured y (oo ▸ here)).1
  change -H.g y (D.a⁻¹ • H.T y) (D.a⁻¹ • H.T y)<1
  rw [(H.g y (D.a⁻¹ • H.T y)).map_smul,(H.g y).map_smul]
  change -(D.a⁻¹*(D.a⁻¹*H.g y (H.T y) (H.T y)))<1
  change 0<1- -(D.a⁻¹^2*H.g y (H.T y) (H.T y)) at strict
  linarith only [strict,show D.a⁻¹*(D.a⁻¹*H.g y (H.T y) (H.T y))=D.a⁻¹^2*H.g y (H.T y) (H.T y) by ring]

#print axioms c30rTrueOriginalLapsePaysEveryRetimedBaseGap
end
end EMClassification.Tod4
