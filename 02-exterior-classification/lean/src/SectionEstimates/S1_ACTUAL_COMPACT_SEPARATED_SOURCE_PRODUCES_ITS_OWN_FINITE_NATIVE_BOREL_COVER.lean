import TOD4_S1_ACTUAL_ORIGINAL_NATIVE_COVER_FOR_ONE_AUXILIARY_SMOOTHER_R3
import TOD2_CORNER_ACTUAL_COMPACT_PATCH_OVERLAPS_DETERMINE_UNIFORM_NORMAL_RADIUS_M13

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4 WedgeEdge
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Recover the actual finite Borel smoothing cover on the compact
source, not on its potentially noninjective physical image.
Each larger source room was already a genuine local inverse of π.
Only the finite relatively compact shrinking is used for gluing. -/
theorem ClassificationInput.actualS1_compact_source_produces_its_own_finite_native_borel_cover
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (Oo : IsOpen O)
    (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (π : X→M) (πc : Continuous π) (K Q : Set X) (Kc : IsCompact K) (KO : MapsTo π K O)
    (rooms : ∀ x∈K,∃ E : OpenPartialHomeomorph X M,x∈E.source∧E.source⊆Q∧EqOn π E E.source) :
    ∃ (J : Finset K) (E : K→OpenPartialHomeomorph X M) (p : K→M)
      (R : (i : K)→ActualS1AuxiliaryBorelRoom H V O (p i)) (U : K→Set X),
      (∀ i∈J,IsOpen (U i) ∧ IsCompact (closure (U i)) ∧
        closure (U i)⊆(E i).source∩π ⁻¹' (R i).ambient ∧
        (E i).source⊆Q ∧ EqOn π (E i) (E i).source) ∧ K⊆⋃ i∈J,U i := by
  classical
  have prep (x : K) := rooms x.val x.property
  choose E X Es EP using prep
  let p (x : K) := π x.val
  let R (x : K) := Classical.choice
    (H.actualS1_auxiliary_native_borel_room_from_same_positive_metric V O Oo KT VS (p x) (KO x.property))
  let D (x : K) := (E x).source∩π ⁻¹' (R x).ambient
  have Do (x : K) : IsOpen (D x) := by
    apply (E x).open_source.inter
    apply IsOpen.preimage πc
    exact (continuousOn_extChartAt (p x)).isOpen_inter_preimage (isOpen_extChartAt_source (p x)) (R x).Uo
  have cov : K⊆⋃ x : K,D x := by
    intro y Y
    have A : y∈D ⟨y,Y⟩ := ⟨X ⟨y,Y⟩,mem_extChartAt_source _,(R ⟨y,Y⟩).pU⟩
    exact mem_iUnion.mpr ⟨⟨y,Y⟩,A⟩
  obtain ⟨idx,U,J,sh,covJ⟩ := gnc_actual_finite_relatively_compact_label_chart_shrinking K Kc D Do cov
  refine ⟨J,E∘idx,p∘idx,fun i=>R (idx i),U,?_,covJ⟩
  intro i _
  exact ⟨(sh i).1,(sh i).2.2.2,(sh i).2.2.1,Es (idx i),EP (idx i)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_compact_source_produces_its_own_finite_native_borel_cover
