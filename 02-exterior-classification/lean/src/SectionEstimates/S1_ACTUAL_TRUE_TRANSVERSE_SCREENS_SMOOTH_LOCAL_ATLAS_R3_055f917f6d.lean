import TOD4_TOD5_S1_ACTUAL_EXACT_FIRST_TEMPORAL_CLOCK_MAKES_THE_TRUE_TRANSVERSE_SLICE_AN_OPEN_CHART_OF_ITS_OWN_QUOTIENT
import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_TRANSITION_SMOOTH_R2

open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The open embedding of an actual transverse screen into
the short temporal quotient gives a genuine open partial
coordinate map, with exactly the selected transverse
representatives as inverse. -/
theorem actualS1_true_open_transverse_screen_gives_an_actual_open_quotient_coordinate_with_its_exact_inverse
    {Q : Type*} [TopologicalSpace Q] (V : Set SpaceModel) (Vo : IsOpen V)
    (v₀ : V) (b : V→Q) (B : IsOpenEmbedding b) :
    ∃ e : OpenPartialHomeomorph Q SpaceModel,
      e.source=range b ∧ e.target=V ∧ b v₀∈e.source ∧
      (∀ x : V,e (b x)=x.val)∧ ∀ x : V,e.symm x.val=b x := by
  let _ : Nonempty V := ⟨v₀⟩
  let P := B.toOpenPartialHomeomorph b
  let Q₀ := Vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V→SpaceModel)
  let e := P.symm.trans Q₀
  have eP (x : V) : P x=b x := congr_fun (B.toOpenPartialHomeomorph_apply b) x
  have eQ (x : V) : Q₀ x=x.val :=
    congr_fun (Vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : V→SpaceModel)) x
  have uP (x : V) : x∈P.source := Set.mem_univ _
  have uQ (x : V) : x∈Q₀.source := Set.mem_univ _
  have eS : e.source=range b := by
    ext z
    change z∈(P.symm.trans Q₀).source↔z∈range b
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · intro Z
      exact ⟨P.symm z,(eP _).symm.trans (P.right_inv Z.1)⟩
    · rintro ⟨x,rfl⟩
      rw [←eP x]
      exact ⟨P.map_source (uP x),uQ (P.symm (P x))⟩
  have eR (x : V) : e (b x)=x.val := by
    rw [←eP x]
    change Q₀ (P.symm (P x))=x.val
    rw [P.left_inv (uP x),eQ]
  have eT : e.target=V := by
    ext y
    constructor
    · intro Y
      let x := e.symm y
      obtain ⟨v,V'⟩ : x∈range b := eS ▸ e.map_target Y
      have E : v.val=y := (eR v).symm.trans ((congrArg e V').trans (e.right_inv Y))
      exact E ▸ v.property
    · intro Y
      let y' : V := ⟨y,Y⟩
      have U : b y'∈e.source := eS.symm ▸ mem_range_self _
      have E := e.map_source U
      rwa [eR] at E
  refine ⟨e,eS,eT,eS.symm ▸ mem_range_self _,eR,?_⟩
  intro x
  rw [←eR x]
  exact e.left_inv (eS.symm ▸ mem_range_self _)

/-- Once the actual short-product transition germs are paid,
this is the manifold structure on the same topological
quotient neighborhood. It does not re-identify labels or
assign a different topology to replace the real short quotient. -/
theorem actualS1_actual_short_quotient_cover_with_true_smooth_transitions_yields_its_own_smooth_base
    {Q ι : Type*} [TopologicalSpace Q]
    (e : ι→OpenPartialHomeomorph Q SpaceModel)
    (cov : ∀ q : Q,∃ i,q∈(e i).source)
    (trans : ∀ i j,ContDiffOn ℝ ∞ ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source) :
    ∃ C : ChartedSpace SpaceModel Q, letI := C
      IsManifold CutModel ∞ Q := by
  classical
  let C : ChartedSpace SpaceModel Q :=
    { atlas := range e
      chartAt := fun q=>e (Classical.choose (cov q))
      mem_chart_source := fun q=>Classical.choose_spec (cov q)
      chart_mem_atlas := fun q=>mem_range_self (Classical.choose (cov q)) }
  refine ⟨C,?_⟩
  let _ : ChartedSpace SpaceModel Q := C
  apply isManifold_of_contDiffOn CutModel ∞ Q
  intro f g F G
  obtain ⟨i,rfl⟩ : f∈range e := F
  obtain ⟨j,rfl⟩ : g∈range e := G
  simpa [CutModel] using trans i j

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_open_transverse_screen_gives_an_actual_open_quotient_coordinate_with_its_exact_inverse
#print axioms EMClassification.Tod4.actualS1_actual_short_quotient_cover_with_true_smooth_transitions_yields_its_own_smooth_base

