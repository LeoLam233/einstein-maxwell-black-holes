import TOD4_TOD5_S1_ACTUAL_TRUE_TRANSVERSE_SCREENS_GIVE_THE_SAME_SHORT_QUOTIENT_ITS_GENUINE_SMOOTH_LOCAL_ATLAS_R3
import Mathlib.Topology.Bases

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

set_option maxHeartbeats 2300000 in
/-- The required smooth base can be the open span of the physical
short-flow charts, not necessarily the whole quotient. Its restricted
transitions are the same native coordinate maps, on exactly the old
signed label germs. -/
theorem actualS1_the_true_open_short_span_has_a_smooth_manifold_structure_with_exactly_its_original_physical_atlas
    {X Q ι : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Q] [T2Space Q] (p : X→Q) (P : IsOpenQuotientMap p)
    (e : ι→OpenPartialHomeomorph Q SpaceModel)
    (D : Set Q) (DE : D = ⋃ i,(e i).source) (DN : D.Nonempty)
    (trans : ∀ i j,ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source) :
    ∃ f : ι→OpenPartialHomeomorph D SpaceModel,
      IsOpen D ∧ SecondCountableTopology D ∧
      (∀ i,(f i).source=Subtype.val ⁻¹' (e i).source ∧
        (∀ x : D, f i x=e i x.val)) ∧
      ∃ C : ChartedSpace SpaceModel D, letI := C
        IsManifold CutModel ∞ D ∧ LocallyCompactSpace D ∧ C.atlas = range f := by
  classical
  let _ : SecondCountableTopology Q := P.secondCountableTopology
  have Do : IsOpen D := by rw [DE]; exact isOpen_iUnion fun i=>(e i).open_source
  let _ : Nonempty D := ⟨⟨DN.choose,DN.choose_spec⟩⟩
  let j := Do.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : D→Q)
  let f (i : ι) := j.trans (e i)
  have jV (x : D) : j x=x.val :=
    congr_fun (Do.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : D→Q)) x
  have s (i : ι) : (f i).source=Subtype.val ⁻¹' (e i).source := by
    ext x
    change x∈(j.trans (e i)).source ↔ x.val∈(e i).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · intro H
      have Z : j x ∈ (e i).source := H.2
      rwa [jV x] at Z
    · intro H
      refine ⟨mem_univ x,?_⟩
      change j x ∈ (e i).source
      rw [jV x]
      exact H
  have cover (x : D) : ∃ i,x∈(f i).source := by
    have X : x.val∈⋃ i,(e i).source := by rw [←DE]; exact x.property
    obtain ⟨i,I⟩ := mem_iUnion.mp X
    exact ⟨i, by rw [s]; exact I⟩
  have T (i k : ι) :
      ContDiffOn ℝ ∞ ((f i).symm.trans (f k)) ((f i).symm.trans (f k)).source := by
    have domain {x : SpaceModel} (X : x∈((f i).symm.trans (f k)).source) :
        x∈((e i).symm.trans (e k)).source ∧
          ((f i).symm.trans (f k)) x=((e i).symm.trans (e k)) x := by
      have H : x∈((e i).symm.trans j.symm).source := X.1
      have H0 : x∈(e i).target := H.1
      have H1 : (e i).symm x∈j.target := H.2
      have J : j (j.symm ((e i).symm x))=(e i).symm x := j.right_inv H1
      have W : (f i).symm x ∈ (f k).source := X.2
      have Q' : (e i).symm x ∈ (e k).source := by
        rw [s k] at W
        have W' : (j.symm ((e i).symm x)).val ∈ (e k).source := W
        rwa [←jV (j.symm ((e i).symm x)),J] at W'
      refine ⟨⟨H0,Q'⟩,?_⟩
      change (e k) (j (j.symm ((e i).symm x)))=(e k) ((e i).symm x)
      rw [J]
    exact ((trans i k).mono (fun _ X=>(domain X).1)).congr (fun _ X=>(domain X).2)
  let C : ChartedSpace SpaceModel D :=
    { atlas := range f
      chartAt := fun q=>f (Classical.choose (cover q))
      mem_chart_source := fun q=>Classical.choose_spec (cover q)
      chart_mem_atlas := fun q=>mem_range_self (Classical.choose (cover q)) }
  refine ⟨f,Do,inferInstance,fun i=>⟨s i,fun x=>congrArg (e i) (jV x)⟩,C,?_⟩
  let _ : ChartedSpace SpaceModel D := C
  have C' : IsManifold CutModel ∞ D := by
    apply isManifold_of_contDiffOn CutModel ∞ D
    intro P Q HP HQ
    obtain ⟨i,rfl⟩ : P∈range f := HP
    obtain ⟨j,rfl⟩ : Q∈range f := HQ
    simpa [CutModel] using (T i j)
  exact ⟨C',ChartedSpace.locallyCompactSpace SpaceModel D,rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_open_short_span_has_a_smooth_manifold_structure_with_exactly_its_original_physical_atlas
