import TOD4_TOD5_S1_ACTUAL_FROM_ONE_RAW_FIRST_ATLAS_ROOM_THE_ACTUAL_LABEL_GETS_ITS_FULL_GENUINE_VISIBLE_PRODUCT_R5
import TOD4_TOD5_S1_ACTUAL_EACH_TRUE_VISIBLE_NATIVE_PRODUCT_SUPPLIES_ITS_OWN_LARGE_EXACT_RECTANGLE_WITH_SIMPLE_COLLAPSE_R3

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- A large native catalogue entry retains the original future vertical
and the physical written chart. Its old anchor is an element of this
very labelled source, not merely a spacetime projection. -/
structure ActualS1TrueFirstCatalogueEntry
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (τ : X→ℝ)
    (V : (y : M)→TVec y) (D : Set X) (x : X) where
  box : ActualS1LargeExactClockRectangle (Y:=SpaceModel) D τ
  N : ActualS1PhysicalTemporalNativeRoom π τ V
  F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel
  old : x∈box.F '' (Ioo (box.a-box.d) (box.a+box.d) ×ˢ box.V)
  loSmooth : ContDiffOn ℝ ∞ box.lo box.V
  hiSmooth : ContDiffOn ℝ ∞ box.hi box.V
  simple : ∀ y∈box.V,box.lo y=box.hi y→fderiv ℝ (box.hi-box.lo) y≠0
  reads : ∀ z∈box.F.source,z∈F.source∧ContDiffAt ℝ ∞ F z∧
    F z=(extChartAt STModel N.p) (π (box.F z))∧N.readsArc (fun t=>box.F (t,z.2)) z.1∧
    π (box.F z)∈(extChartAt STModel N.p).source∧
    ∃ v,HasDerivAt (fun t=>F (t,z.2)) v z.1∧
      ChartTimelike (coordTensor H.g N.p) (writtenTime H.timeDirection N.p) (F z) v

set_option maxHeartbeats 2800000 in
/-- Build one genuine raw catalogue entry from the first atlas
room at one actual retained old label, with no provisional
large rectangle or independently prescribed causal column. -/
theorem ClassificationInput.actualS1_one_raw_retained_copy_label_pays_its_large_exact_native_catalogue_entry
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
      Nonempty (ActualS1TrueFirstCatalogueEntry H (π∘(Subtype.val : Q→M)) τ V
        (Subtype.val ⁻¹' D₀) (⟨i k,kQ⟩ : Q)) := by
  intro L K i FE Q Qo π πC back k kI kQ τ V A p U Uo US same src τS VS fut X₀ e g b w β D₀ margin
  let P := π∘(Subtype.val : Q→M)
  let x₀ : Q := ⟨i k,kQ⟩
  let a := τ x₀
  let D : Set Q := Subtype.val ⁻¹' D₀
  obtain ⟨N,E,F,Np,NA,F₀,Fx,FU,_,_,ES,FR,shape,_⟩ :=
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
  have cl (z : ℝ×SpaceModel) (Z : z∈F.source) : τ (F z)=z.1 := (FR z Z).2.1
  obtain ⟨G,E₀,_,_,old,Ls,Hs,SC⟩ :=
    actualS1_one_genuine_four_shape_physical_product_produces_one_own_large_exact_clock_rectangle_preserving_simple_edge
      D τ F a 0 F₀ cl shape
  have old' : x₀∈G.F '' (Ioo (G.a-G.d) (G.a+G.d) ×ˢ G.V) := by rwa [Fx] at old
  refine ⟨⟨G,N,E,old',Ls,Hs,SC,?_⟩⟩
  intro z Z
  rw [E₀] at Z ⊢
  exact ⟨(FR z Z).1,ES z (FR z Z).1,by rw [Np]; exact EP z Z,
    (FR z Z).2.2.2,by rw [Np]; exact EX z Z,by rw [Np]; exact FB z Z⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_one_raw_retained_copy_label_pays_its_large_exact_native_catalogue_entry
