import C30RTod5TheActualSmoothLogCollarWritersPayTheWholeOriginalCoreAndAngularAtlasR2

namespace EMClassification.Tod4
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section

variable {Q E : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The true extended orbit chart is itself an open chart because this
original quotient has its boundaryless model. -/
def c30rTod5OriginalOpenCoreSpatialChart (q : Q) : OpenPartialHomeomorph Q SpaceModel where
  toPartialEquiv := extChartAt CutModel q
  open_source := isOpen_extChartAt_source q
  open_target := isOpen_extChartAt_target q
  continuousOn_toFun := by
    have S : ContMDiffOn CutModel CutModel ∞ (extChartAt CutModel q) (extChartAt CutModel q).source := by
      intro x X
      exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using X)).contMDiffWithinAt
    exact S.continuousOn
  continuousOn_invFun := (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).continuousOn

/-- Only the fixed linear packing from time-radius/angular spatial slots
to the manuscript's native spatial model is used. -/
def c30rTod5OriginalOrbitCoreChartPacked (L : (ℝ×E)≃L[ℝ]SpaceModel) (q : Q) :
    OpenPartialHomeomorph Q (ℝ×E) :=
  (c30rTod5OriginalOpenCoreSpatialChart q).trans L.symm.toHomeomorph.toOpenPartialHomeomorph

theorem c30rTod5_the_literal_core_chart_packing_has_its_exact_original_source_and_value
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (q : Q) :
    let f := c30rTod5OriginalOrbitCoreChartPacked L q
    f.source=(extChartAt CutModel q).source ∧
    (∀ p,L (f p)=(extChartAt CutModel q) p) ∧ q∈f.source := by
  intro f
  have src : f.source=(extChartAt CutModel q).source := by
    ext p
    change (p∈(extChartAt CutModel q).source ∧
      (extChartAt CutModel q) p∈(univ : Set SpaceModel)) ↔ p∈(extChartAt CutModel q).source
    simp only [mem_univ,and_true]
  refine ⟨src,fun p=>L.apply_symm_apply ((extChartAt CutModel q) p),?_⟩
  rw [src]
  exact mem_extChartAt_source q

/-- The same actual core map and inverse pay the two smooth chart prices
required in the comparison with the real log collar charts. -/
theorem c30rTod5_the_literal_original_core_chart_and_its_packed_inverse_are_smooth_on_their_actual_open_domains
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (q : Q) :
    let f := c30rTod5OriginalOrbitCoreChartPacked L q
    ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ f f.source ∧
    ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ f.symm f.target := by
  intro f
  let e := extChartAt CutModel q
  have wr : ContMDiff CutModel (RModel.prod (𝓘(ℝ,E))) ∞ L.symm := by
    change ContMDiff (𝓘(ℝ,SpaceModel)) ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) ∞ L.symm
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact L.symm.contDiff.contMDiff
  have rd : ContMDiff (RModel.prod (𝓘(ℝ,E))) CutModel ∞ L := by
    change ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))) (𝓘(ℝ,SpaceModel)) ∞ L
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact L.contDiff.contMDiff
  have src : f.source=e.source :=
    (c30rTod5_the_literal_core_chart_packing_has_its_exact_original_source_and_value L q).1
  have wrote : ContMDiffOn CutModel CutModel ∞ e e.source := by
    intro x X
    exact (contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using X)).contMDiffWithinAt
  have read : ContMDiffOn CutModel CutModel ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q
  constructor
  · have H : ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ (L.symm∘e) e.source :=
      wr.comp_contMDiffOn wrote
    change ContMDiffOn CutModel (RModel.prod (𝓘(ℝ,E))) ∞ (L.symm∘e) f.source
    rwa [src]
  · have into : MapsTo L f.target e.target := by
      intro z Z
      change z∈(univ : Set (ℝ×E)) ∧ L z∈e.target at Z
      exact Z.2
    change ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (e.symm ∘ L) f.target
    exact read.comp rd.contMDiffOn into

/-- Instantiating the signed filling with the actual packed core charts
also gives both directions of native core membership, and its exact
physical native-coordinate value. This is the interface needed by the
old and horizontal cap tensors on their unchanged original regions. -/
theorem c30rTod5_the_actual_signed_core_atlas_owns_its_native_chart_entry_exit_and_coordinate_reading
    {K : Set Q} {d : K→ℝ} {T : Type*}
    (A : ActualFillingOriginalInteriorAndTerminalCharts d Q T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (src : ∀ p,(A.core p).source=Subtype.val ⁻¹'
      ((c30rTod5OriginalOrbitCoreChartPacked L p).source∩{q:Q|∃ x : K,x.val=q ∧ 0<d x}))
    (read : ∀ p x,x∈(A.core p).source→A.core p x=c30rTod5OriginalOrbitCoreChartPacked L p x.val) :
    (∀ p x,x∈(A.core p).source→
      x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val) ∧
    (∀ p (x : K),0<d x→x.val∈(extChartAt CutModel p).source→x∈(A.core p).source) := by
  constructor
  · intro p x X
    have S := X
    rw [src p] at S
    have chart := c30rTod5_the_literal_core_chart_packing_has_its_exact_original_source_and_value L p
    exact ⟨chart.1 ▸ S.1,(congrArg L (read p x X)).trans (chart.2.1 x.val)⟩
  · intro p x D X
    rw [src p]
    have chart := c30rTod5_the_literal_core_chart_packing_has_its_exact_original_source_and_value L p
    exact ⟨chart.1.symm ▸ X,x,rfl,D⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_literal_original_core_chart_and_its_packed_inverse_are_smooth_on_their_actual_open_domains
#print axioms EMClassification.Tod4.c30rTod5_the_actual_signed_core_atlas_owns_its_native_chart_entry_exit_and_coordinate_reading
