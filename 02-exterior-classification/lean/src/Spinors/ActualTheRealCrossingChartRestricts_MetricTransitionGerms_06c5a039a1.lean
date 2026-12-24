import integration_tod3.SpinActualTheRestrictedSpinLiftSuppliesItsExactOrdinaryAmbientDoubleChartRows
import integration_tod3.SpinActualTheCoherentSmoothQuaternionAtEveryTrueStarGivesARealFrameAndFibreCoordinatesOnTheWholeUncutOriginalTail

/-!
The collar coordinate is the chosen physical crossing chart of the
double. Its inward restriction acts on the genuine half subtype even
though its ambient center lies on the seam. Both transitions to each
old chart have their original written germs. In particular they do
not acquire an independent Jacobian, handedness, or smooth proof.
-/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4 SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {U : Set M} (Uo : IsOpen U) [Nonempty U]
  (A : ActualSpatialMetricAtlas M)

def actualSpinTheInwardRestrictionOfTheChosenCrossingChart (p : M) :
    OpenPartialHomeomorph U SpaceModel :=
  (ActualSpatialMetricAtlas.restrictOpenInclusion U Uo).trans (A.chart p)

namespace ActualSpatialMetricAtlas

theorem actualSpinInwardCrossing_point (p : M) (x : U) :
    actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A p x=A.chart p x.val := by
  change A.chart p (restrictOpenInclusion U Uo x)=_
  rw [restrictOpenInclusion_apply]

theorem actualSpinInwardCrossing_source (p : M) :
    (actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A p).source=
      (Subtype.val : U→M) ⁻¹' (A.chart p).source := by
  rw [actualSpinTheInwardRestrictionOfTheChosenCrossingChart,OpenPartialHomeomorph.trans_source]
  change (Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)).source ∩
    (restrictOpenInclusion U Uo) ⁻¹' (A.chart p).source=_
  rw [Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source,univ_inter]
  ext x
  change restrictOpenInclusion U Uo x∈(A.chart p).source↔x.val∈(A.chart p).source
  rw [restrictOpenInclusion_apply]

theorem actualSpinInwardCrossing_target (p : M) :
    (actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A p).target=A.halfWrittenTarget U p := by
  rw [actualSpinTheInwardRestrictionOfTheChosenCrossingChart,OpenPartialHomeomorph.trans_target,
    restrictOpenInclusion_target]
  rfl

theorem actualSpinInwardCrossing_inverse (p : M) (y : SpaceModel)
    (hy : y∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A p).target) :
    ((actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A p).symm y).val=(A.chart p).symm y := by
  let e := A.chart p
  let K := restrictOpenInclusion U Uo
  have h : e.symm y∈K.target := by
    rw [restrictOpenInclusion_target]
    have u := A.actualSpinInwardCrossing_target Uo p ▸ hy
    exact u.2
  change (K.symm (e.symm y)).val=e.symm y
  rw [←restrictOpenInclusion_apply U Uo (K.symm (e.symm y)),K.right_inv h]

theorem actual_spin_the_two_transition_germs_of_the_same_inward_crossing_and_native_half_chart_are_exactly_their_original_ambient_germs
    (o : M) (p : U) :
    let L := A.restrictOpen U Uo
    let e := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    (∀ y∈e.target,
      actualSpinAnnularForward e (L.chart p)=ᶠ[𝓝 y] A.transition o p.val) ∧
    (∀ y∈(L.chart p).target,
      actualSpinAnnularForward (L.chart p) e=ᶠ[𝓝 y] A.transition p.val o) := by
  intro L e
  refine ⟨?_,?_⟩
  · intro y hy
    filter_upwards [e.open_target.eventually_mem hy] with z hz
    change A.restrictOpenChart U Uo p (e.symm z)=A.chart p.val ((A.chart o).symm z)
    rw [A.restrictOpenChart_apply U Uo p,A.actualSpinInwardCrossing_inverse Uo o z hz]
  · intro y hy
    filter_upwards [(L.chart p).open_target.eventually_mem hy] with z hz
    change e ((A.restrictOpenChart U Uo p).symm z)=A.chart o ((A.chart p.val).symm z)
    rw [A.actualSpinInwardCrossing_point Uo o,A.restrictOpenChart_inv_apply U Uo p z hz]

theorem actual_spin_the_true_inward_crossing_reads_both_ambient_chart_overlaps_and_all_smooth_coordinate_jets_at_their_own_angles
    (o : M) (p : U)
    (sm : ∀ a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b)) :
    let L := A.restrictOpen U Uo
    let e := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    ((actualSpinAnnularChartOverlap e (L.chart p) : Set SpaceModel)⊆A.spinOverlap o p.val) ∧
    ((actualSpinAnnularChartOverlap (L.chart p) e : Set SpaceModel)⊆A.spinOverlap p.val o) ∧
    ContDiffOn ℝ ∞ (actualSpinAnnularForward e (L.chart p)) (actualSpinAnnularChartOverlap e (L.chart p)) ∧
    ContDiffOn ℝ ∞ (actualSpinAnnularForward (L.chart p) e) (actualSpinAnnularChartOverlap (L.chart p) e) := by
  intro L e
  have f (y : SpaceModel) (hy : y∈(actualSpinAnnularChartOverlap e (L.chart p) : Set SpaceModel)) :
      y∈(A.spinOverlap o p.val : Set SpaceModel) := by
    have h : y∈A.halfWrittenTarget U o := A.actualSpinInwardCrossing_target Uo o ▸ hy.1
    refine ⟨h.1,?_⟩
    have my := A.restrictOpenChart_mem_ambient U Uo p (e.symm y) hy.2
    rw [A.actualSpinInwardCrossing_inverse Uo o y hy.1] at my
    exact my
  have b (y : SpaceModel) (hy : y∈(actualSpinAnnularChartOverlap (L.chart p) e : Set SpaceModel)) :
      y∈(A.spinOverlap p.val o : Set SpaceModel) := by
    have h : y∈A.halfWrittenTarget U p.val := A.restrictOpenChart_target U Uo p ▸ hy.1
    refine ⟨h.1,?_⟩
    have my := hy.2
    change (L.chart p).symm y∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).source at my
    rw [A.actualSpinInwardCrossing_source Uo o] at my
    change ((A.restrictOpenChart U Uo p).symm y).val∈(A.chart o).source at my
    rw [A.restrictOpenChart_inv_apply U Uo p y hy.1] at my
    exact my
  obtain ⟨g,h⟩ := A.actual_spin_the_two_transition_germs_of_the_same_inward_crossing_and_native_half_chart_are_exactly_their_original_ambient_germs Uo o p
  refine ⟨fun y hy=>f y hy,fun y hy=>b y hy,?_,?_⟩
  · intro y hy
    have O := (A.spinOverlap o p.val).isOpen.mem_nhds (f y hy)
    exact ((((sm o p.val) y (f y hy)).contDiffAt O).congr_of_eventuallyEq (g y hy.1)).contDiffWithinAt
  · intro y hy
    have O := (A.spinOverlap p.val o).isOpen.mem_nhds (b y hy)
    exact ((((sm p.val o) y (b y hy)).contDiffAt O).congr_of_eventuallyEq (h y hy.1)).contDiffWithinAt

theorem actual_spin_the_true_inward_crossing_and_an_ordinary_half_chart_have_the_full_ambient_overlap_in_the_reverse_direction
    (o : M) (p : U) (inside : (A.chart p.val).source⊆U) :
    let C := A.restrictOpen U Uo
    let e := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    (actualSpinAnnularChartOverlap (C.chart p) e : Set SpaceModel)=(A.spinOverlap p.val o : Set SpaceModel) := by
  intro C e
  ext y
  constructor
  · intro H
    have E : y∈A.halfWrittenTarget U p.val := A.restrictOpenChart_target U Uo p ▸ H.1
    refine ⟨E.1,?_⟩
    have Q := H.2
    change (C.chart p).symm y∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).source at Q
    rw [A.actualSpinInwardCrossing_source Uo o] at Q
    change ((A.restrictOpenChart U Uo p).symm y).val∈(A.chart o).source at Q
    rwa [A.restrictOpenChart_inv_apply U Uo p y H.1] at Q
  · intro H
    have HY : y∈(C.chart p).target := by
      change y∈(A.restrictOpenChart U Uo p).target
      rw [A.restrictOpenChart_target U Uo p]
      exact ⟨H.1,inside ((A.chart p.val).map_target H.1)⟩
    refine ⟨HY,?_⟩
    change (C.chart p).symm y∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).source
    rw [A.actualSpinInwardCrossing_source Uo o]
    change ((A.restrictOpenChart U Uo p).symm y).val∈(A.chart o).source
    rw [A.restrictOpenChart_inv_apply U Uo p y HY]
    exact H.2


theorem actual_spin_the_chosen_crossing_and_a_wholly_inward_ordinary_chart_keep_the_full_forward_ambient_overlap
    (o : M) (p : U) (inside : (A.chart p.val).source⊆U) :
    let C := A.restrictOpen U Uo
    let e := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    (actualSpinAnnularChartOverlap e (C.chart p) : Set SpaceModel)=(A.spinOverlap o p.val : Set SpaceModel) := by
  intro C e
  ext y
  constructor
  · intro H
    have E : y∈A.halfWrittenTarget U o := A.actualSpinInwardCrossing_target Uo o ▸ H.1
    refine ⟨E.1,?_⟩
    have J := A.restrictOpenChart_mem_ambient U Uo p (e.symm y) H.2
    rwa [A.actualSpinInwardCrossing_inverse Uo o y H.1] at J
  · intro H
    have HY : y∈e.target := by
      change y∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).target
      rw [A.actualSpinInwardCrossing_target Uo o]
      exact ⟨H.1,inside H.2⟩
    refine ⟨HY,?_⟩
    change e.symm y∈(A.restrictOpenChart U Uo p).source
    rw [A.restrictOpenChart_source U Uo p]
    change (e.symm y).val∈(A.chart p.val).source
    rw [A.actualSpinInwardCrossing_inverse Uo o y HY]
    exact H.2

end ActualSpatialMetricAtlas
#print axioms ActualSpatialMetricAtlas.actual_spin_the_true_inward_crossing_reads_both_ambient_chart_overlaps_and_all_smooth_coordinate_jets_at_their_own_angles
#print axioms ActualSpatialMetricAtlas.actual_spin_the_true_inward_crossing_and_an_ordinary_half_chart_have_the_full_ambient_overlap_in_the_reverse_direction
#print axioms ActualSpatialMetricAtlas.actual_spin_the_chosen_crossing_and_a_wholly_inward_ordinary_chart_keep_the_full_forward_ambient_overlap
end
end EMClassification.Tod3.SpinClifford
