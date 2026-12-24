import DOC_ACTUAL_FAR_CUT_ONE_BRANCH_R2

open Set
open scoped Manifold ContDiff Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

abbrev ClassificationInput.FarLabel (H : ClassificationInput (M:=M) (S:=S)) :=
  {x : SpaceModel // H.R < ‖x‖}

noncomputable def ClassificationInput.actualTailCut
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.FarLabel) : H.cutInExterior :=
  ⟨H.originalTailStationaryLine (H.selectedEnd.ι x.val) ⟨x.val,x.property,rfl⟩ 0,
    (H.actualTailOrbitUniqueCut x.val x.property).1⟩

theorem ClassificationInput.actualTailCut_val
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.FarLabel) :
    (H.actualTailCut x).val.val = H.selectedEnd.ι x.val :=
  H.flow.zero _

theorem ClassificationInput.actualTailCut_isOpenMap
    (H : ClassificationInput (M:=M) (S:=S)) : IsOpenMap H.actualTailCut := by
  intro O ho
  let E := H.selectedEnd
  let j := H.cut.inclusion
  let V : Set SpaceModel := Subtype.val '' O
  have hlabel : IsOpen {x : SpaceModel | H.R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hV : IsOpen V := hlabel.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  let U : Set S := E.site ∩ E.cutChartInverse ⁻¹' V
  have hU : IsOpen U := E.chartInverseSmooth.continuousOn.isOpen_inter_preimage E.site_open hV
  have hTop : (inferInstance : TopologicalSpace S) =
      TopologicalSpace.induced j (inferInstance : TopologicalSpace M) :=
    H.cut.embedding.isInducing.eq_induced
  have hUi : @IsOpen S (TopologicalSpace.induced j (inferInstance : TopologicalSpace M)) U := by
    rw [← hTop]
    exact hU
  obtain ⟨A,hA,hAU⟩ := isOpen_induced_iff.mp hUi
  have imageEq : H.actualTailCut '' O = (fun z : H.cutInExterior => z.val.val) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have pos := H.beyond_original_radius.trans x.property
      have ht : E.cutChart x.val ∈ U := by
        refine ⟨E.chartTo pos,?_⟩
        change E.cutChartInverse (E.cutChart x.val) ∈ V
        rw [E.chartLeft pos]
        exact ⟨x,hx,rfl⟩
      change (H.actualTailCut x).val.val ∈ A
      rw [H.actualTailCut_val, E.sameCut pos]
      change E.cutChart x.val ∈ j ⁻¹' A
      rw [hAU]
      exact ht
    · intro hz
      obtain ⟨p,hp⟩ : z.val.val ∈ range j := z.property
      have hpU : p ∈ U := by
        rw [← hAU]
        change j p ∈ A
        rw [hp]
        exact hz
      obtain ⟨x,hx,he⟩ : E.cutChartInverse p ∈ V := hpU.2
      have ht : E.cutChart x.val = p := by rw [he]; exact E.chartRight hpU.1
      refine ⟨x,hx,Subtype.ext (Subtype.ext ?_)⟩
      rw [H.actualTailCut_val, E.sameCut (H.beyond_original_radius.trans x.property)]
      exact (congrArg j ht).trans hp
  rw [imageEq]
  exact hA.preimage (continuous_subtype_val.comp continuous_subtype_val)

noncomputable def ClassificationInput.actualTailQuotient
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.FarLabel) :
    OrbitSpace H.flow H.outside :=
  H.actualOrbitProjection (H.actualTailCut x).val

theorem ClassificationInput.actualTailQuotient_openEmbedding
    (H : ClassificationInput (M:=M) (S:=S)) :
    Topology.IsOpenEmbedding H.actualTailQuotient := by
  have hc₀ : Continuous (fun x : H.FarLabel => H.selectedEnd.ι x.val) :=
    H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun x => H.beyond_original_radius.trans x.property)
  have hc : Continuous H.actualTailCut := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    have eq : Subtype.val ∘ Subtype.val ∘ H.actualTailCut =
        (fun x : H.FarLabel => H.selectedEnd.ι x.val) :=
      funext (H.actualTailCut_val)
    exact eq.symm ▸ hc₀
  have hπ : Continuous H.actualOrbitProjection :=
    H.actualOutsideOrbitOpenProjection.continuous
  have hval : Continuous (fun z : H.cutInExterior => z.val) := continuous_subtype_val
  have hcont : Continuous H.actualTailQuotient :=
    hπ.comp (hval.comp hc)
  have hinj : Function.Injective H.actualTailQuotient := by
    intro x y he
    have hp := (H.actualTailOrbitUniqueCut y.val y.property).2
      (H.actualTailCut x).val (H.actualTailCut x).property he
    have hy : (H.actualTailCut x).val.val = (H.actualTailCut y).val.val :=
      congrArg Subtype.val hp
    simp only [H.actualTailCut_val] at hy
    let u : {z : SpaceModel // H.selectedEnd.R₀ < ‖z‖} :=
      ⟨x.val,H.beyond_original_radius.trans x.property⟩
    let v : {z : SpaceModel // H.selectedEnd.R₀ < ‖z‖} :=
      ⟨y.val,H.beyond_original_radius.trans y.property⟩
    have uv : u = v := H.selectedEnd.embedded.injective hy
    have erv := congrArg (fun z : {p : SpaceModel // H.selectedEnd.R₀ < ‖p‖} => z.val) uv
    exact Subtype.ext erv
  have hopen : IsOpenMap H.actualTailQuotient := by
    intro O hO
    let O' : Set H.cutInExterior := H.actualTailCut '' O
    have hO' : IsOpen O' := H.actualTailCut_isOpenMap O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    have hxx : H.actualTailCut x ∈ O' := ⟨x,hx,rfl⟩
    obtain ⟨V,hV,hxV,inside⟩ := H.actualFarOrbitProjection_staysIn x.val x.property O' hO' hxx
    obtain ⟨W,hW,hxW,existsCut⟩ := H.actualFarCutOneBranch x.val x.property
    refine Filter.mem_of_superset ((hV.inter hW).mem_nhds ⟨hxV,hxW⟩) ?_
    rintro q ⟨hqV,hqW⟩
    obtain ⟨u,hu,_⟩ := existsCut q hqW
    have umem : u ∈ O' := inside (by change H.actualOrbitProjection u.val ∈ V; rw [hu]; exact hqV)
    obtain ⟨y,hy,rfl⟩ := umem
    exact ⟨y,hy,hu⟩
  exact Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨hcont,hinj,hopen⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualTailCut_isOpenMap
#print axioms EMClassification.ClassificationInput.actualTailQuotient_openEmbedding
