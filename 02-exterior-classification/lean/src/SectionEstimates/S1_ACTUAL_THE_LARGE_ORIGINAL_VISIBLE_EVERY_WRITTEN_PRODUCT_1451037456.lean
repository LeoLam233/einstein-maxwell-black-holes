import TOD4_TOD5_S1_ACTUAL_ONE_RAW_SELECTED_LABEL_PAYS_ITS_STRUCTURED_LARGE_NATIVE_CATALOGUE_ENTRY_WITH_THE_TRUE_FUTURE_COLUMN
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_NATIVE_PRODUCT_HAS_A_WHOLE_SMOOTH_INVERSE_ROOM_NOT_MERELY_ITS_CENTER_JET_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The retained larger exact product also carries the actual
written smooth inverse at every point of its source. The added
field concerns its same original coordinates, not a new branch. -/
structure ActualS1SmoothFirstCatalogueEntry
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (τ : X→ℝ)
    (V : (y : M)→TVec y) (D : Set X) (x : X) extends
    ActualS1TrueFirstCatalogueEntry H π τ V D x where
  inverseSmooth : ∀ z∈box.F.source,ContDiffAt ℝ ∞ F.symm (F z)

set_option maxHeartbeats 2800000 in
/-- Build one genuine raw catalogue entry from the first atlas
room at one actual retained old label, with no provisional
large rectangle or independently prescribed causal column. -/
theorem ClassificationInput.actualS1_one_raw_retained_copy_label_pays_its_large_exact_native_catalogue_entry_with_the_full_smooth_inverse
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (i : K→M) (_FE : IsEmbedding i)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M) (_πC : ContinuousOn π Q)
      (_back : ∀ z : K,i z∈Q→π (i z)=z.val.point)
      (k : K) (_kI : k.val∈interior K) (kQ : i k∈Q)
      (τ : Q→ℝ) (V : (y : M)→TVec y)
      (A : OpenPartialHomeomorph Q M) (p : M) (U : Set Q)
      (_Uo : IsOpen U) (_US : U⊆A.source) (_same : EqOn (π∘(Subtype.val : Q→M)) A A.source)
      (_src : MapsTo (π∘(Subtype.val : Q→M)) U (extChartAt STModel p).source)
      (_τS : ContMDiffOn STModel 𝓘(ℝ,ℝ) ∞ (τ∘A.symm) (A '' U))
      (_VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
      (_fut : ∀ x∈U,FutureTimelike H.g H.timeDirection (π x.val) (V (π x.val)))
      (_X₀ : (⟨i k,kQ⟩ : Q)∈U),
      let e := extChartAt STModel p
      let g := coordTensor H.g p
      let b := H.actualS1AuxiliaryWrittenMetric V p
      let w := writtenTime V p
      let β := τ∘A.symm∘e.symm
      let D₀ := Q∩i '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      (∀ x∈U,∀ v : SpaceTimeModel,chartB b (e (π x.val)) v v=1 →
        chartB g (e (π x.val)) v v≤0 →
        chartB g (e (π x.val)) v (w (e (π x.val)))≤0 →
        (1/2:ℝ)≤fderiv ℝ β (e (π x.val)) v) →
      Nonempty (ActualS1SmoothFirstCatalogueEntry H (π∘(Subtype.val : Q→M)) τ V
        (Subtype.val ⁻¹' D₀) (⟨i k,kQ⟩ : Q)) := by
  intro L K i FE Q Qo π πC back k kI kQ τ V A p U Uo US same src τS VS fut X₀ e g b w β D₀ margin
  let P := π∘(Subtype.val : Q→M)
  let x₀ : Q := ⟨i k,kQ⟩
  let a := τ x₀
  let D : Set Q := Subtype.val ⁻¹' D₀
  obtain ⟨N,E,F,Np,NA,F₀,Fx,FU,_,⟨T,Td⟩,ES,FR,shape,_⟩ :=
    H.actualS1_own_raw_first_temporal_atlas_room_at_one_retained_label_builds_its_actual_selected_visible_product
      K i FE Q Qo π πC back k kI kQ τ V A p U Uo US same src τS VS fut X₀ margin
  have EP (q : ℝ×SpaceModel) (Z : q∈F.source) : E q=e (P (F q)) := (FR q Z).2.2.1
  have EX (q : ℝ×SpaceModel) (Z : q∈F.source) : P (F q)∈e.source := src (FU (F.map_source Z))
  have FB (q : ℝ×SpaceModel) (Z : q∈F.source) :
      ∃ v,HasDerivAt (fun t=>E (t,q.2)) v q.1∧
        ChartTimelike g (writtenTime H.timeDirection p) (E q) v := by
    have pol : (q.1,q.2)=q := rfl
    have C : (q.1,q.2)∈F.source := pol.symm ▸ Z
    obtain ⟨v,V',T⟩ :=
      H.actualS1_actual_first_native_room_and_its_same_product_pay_the_genuine_future_written_time_column
        P τ V A p U Uo US same src τS VS fut (F q) (FU (F.map_source Z)) N Np NA
        F E q.1 q.2 C (congrArg F pol) EP (FR q Z).2.2.2 margin
    exact ⟨v,V',by rw [EP q Z]; exact T⟩
  have dim : Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  obtain ⟨W,Wo,W₀,WE,invW,_⟩ :=
    actualS1_true_native_product_has_one_smaller_wholly_smooth_inverse_room_and_full_jet_throughout
      E (a,0) (FR _ F₀).1 (fun z Z=>(ES z Z).contDiffWithinAt) T Td dim
  let F' := F.restrOpen W Wo
  let E' := E.restrOpen W Wo
  have F₀' : (a,0)∈F'.source := ⟨F₀,W₀⟩
  have cl (z : ℝ×SpaceModel) (Z : z∈F'.source) : τ (F' z)=z.1 := (FR z Z.1).2.1
  have shape' : ActualS1ExactVisibleNativeProductForm
      ((fun z : SpaceModel×ℝ=>(F' (z.2,z.1)).val) ⁻¹' D₀) 0 a := shape
  obtain ⟨G,E₀,_,_,old,Ls,Hs,SC⟩ :=
    actualS1_one_genuine_four_shape_physical_product_produces_one_own_large_exact_clock_rectangle_preserving_simple_edge
      D τ F' a 0 F₀' cl shape'
  have old' : x₀∈G.F '' (Ioo (G.a-G.d) (G.a+G.d) ×ˢ G.V) := by rwa [show F' (a,0)=x₀ from Fx] at old
  have Wimg : IsOpen (E '' W) := E.isOpen_image_of_subset_source Wo WE
  refine ⟨⟨⟨G,N,E',old',Ls,Hs,SC,?_⟩,?_⟩⟩
  · intro z Z
    rw [E₀] at Z ⊢
    have Y : z∈E.source := (FR z Z.1).1
    exact ⟨⟨Y,Z.2⟩,ES z Y,by rw [Np]; exact EP z Z.1,
      (FR z Z.1).2.2.2,by rw [Np]; exact EX z Z.1,by rw [Np]; exact FB z Z.1⟩
  · intro z Z
    have ZW : z∈W := (show z∈F'.source by rwa [←E₀]).2
    exact invW.contDiffAt (Wimg.mem_nhds ⟨z,ZW,rfl⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_raw_retained_copy_label_pays_its_large_exact_native_catalogue_entry_with_the_full_smooth_inverse
