import TOD4_GRAPH_ACTUAL_FILLING_LOCAL_MESH_ACTUAL_LIFT_R4
import TOD4_GRAPH_ACTUAL_FILLING_FINITE_PARTITION_RANK_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_READ_R7
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_L2_NORM_ENERGY_R3

/-! Actual finite approximation of the original native graph,
using the common physical energy and a fixed smooth square
partition. The same physical height, not a separate atlas tuple,
is approximated after reconstructing all localized cubes. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [Fintype ι]

omit [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B] [T2Space B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [Fintype ι] in
private theorem actualFilling_physical_L2_sum_native_ae
    (μ : Measure B) (s : Finset ι) (f : ι→Lp ℝ 2 μ) :
    ((∑ i∈s,f i : Lp ℝ 2 μ):B→ℝ)=ᵐ[μ] fun x=>∑ i∈s,f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ((0:Lp ℝ 2 μ):B→ℝ)=ᵐ[μ] (0 : B→ℝ)
    exact Lp.coeFn_zero ℝ 2 μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),ih] with x hx e
    rw [Finset.sum_insert hi,hx]
    change f i x+(∑ j∈s,f j) x=f i x+∑ j∈s,f j x
    rw [e]

omit [IsManifold CutModel ∞ B] in
set_option maxHeartbeats 1700000 in
theorem actualFilling_native_physical_compactness_of_same_graph
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (BC : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (unit : ∀ x,∑ k,(β k x)^2=1) :
    let βC := fun j=>(BC j).continuous
    let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j)) he β βC βS
    ∀ δ>0,∃ K : Submodule ℝ (Lp ℝ 2 A.volume),∃ _ : FiniteDimensional ℝ K,
      ∀ w : StationaryGraphCompleted D,‖w‖≤1→
        ∃ y : K,‖stationaryGraphCompleteScalar D w-(y:Lp ℝ 2 A.volume)‖≤δ := by
  classical
  intro βC D
  let μ := A.volume
  let F := ActualFillingGradientSlots ι
  let L := StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)
  let I := {w : L//w∈D ∧ ‖w‖≤2}
  have read (j : I) := actualFilling_native_core_reads_same_height μ
    (fun k=>A.chart (p k)) he β βC βS j.val j.property.1
  choose u uS um hU hG using read
  let g := fun j : I=>actualFillingWeightedGradient (fun k=>A.chart (p k)) β (u j)
  have bound (j : I) : (∫ x,(u j x)^2 ∂μ)+(∫ x,‖g j x‖^2 ∂μ)≤4 := by
    rw [←actualFilling_native_L2_norm_is_same_physical_energy μ j.val (u j) (g j) (hU j) (hG j)]
    exact (pow_le_pow_left₀ (norm_nonneg _) j.property.2 2).trans_eq (by norm_num)
  let K := fun k=>tsupport (β k) ∪ {p k}
  have Kc (k : ι) : IsCompact (K k) :=
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)).union isCompact_singleton
  have Kn (k : ι) : (K k).Nonempty := ⟨p k,Or.inr rfl⟩
  have Ks (k : ι) : K k⊆(A.chart (p k)).source :=
    union_subset (βS k) (singleton_subset_iff.mpr (A.memSource (p k)))
  have H (k : ι) := actualFilling_same_native_local_mesh_and_physical_return A p he β BC βS k (K k)
    (Kc k) (Kn k) (Ks k) subset_union_left u uS 4 (by norm_num) bound
  choose R V S P approximate using H
  let s : I→Lp ℝ 2 μ := fun j=>stationaryGraphScalarRead j.val
  have same (j : I) : ∑ k,S k (V k j)=s j := by
    apply Lp.ext
    filter_upwards [actualFilling_physical_L2_sum_native_ae μ Finset.univ (fun k=>S k (V k j)),
      eventually_all.mpr (fun k=>P k j),hU j] with x E G C
    change (∑ k,S k (V k j) : Lp ℝ 2 μ) x=stationaryGraphScalarRead j.val x
    rw [E,C]
    simp only [G,←Finset.sum_mul,unit,one_mul]
  have trial : ∀ δ>0,∃ K : Submodule ℝ (Lp ℝ 2 μ),∃ _ : FiniteDimensional ℝ K,
      ∀ j : I,∃ y : K,‖s j-(y:Lp ℝ 2 μ)‖≤δ :=
    actualFilling_finite_rank_from_same_partition S s V same approximate
  apply actualFilling_finite_core_approximation_passes_to_same_completion D
  intro δ dp
  obtain ⟨M,mF,H⟩ := trial δ dp
  exact ⟨M,mF,fun w hw e=>H ⟨w,hw,e⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_physical_compactness_of_same_graph