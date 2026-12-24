import TOD4_TOD5_S1_ACTUAL_ONE_LIFTED_NATIVE_CLOCK_PRODUCT_READS_THE_FOUR_VISIBLE_FORMS_AT_ITS_GENUINE_RETAINED_LABEL_R4
import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_NORMALIZED_CLOCK_COLUMN_IN_A_TRUE_NATIVE_PRODUCT_IS_FUTURE_TIMELIKE_R3
import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3300000 in
/-- The first real temporal atlas, at the actual lifted raw
label, pays the physical open product, its original affine
clock, and the true selected DOC's exact local vertical
shape. There is no independently supplied product, future
column, or horizon-cleaving assumption. -/
theorem ClassificationInput.actualS1_own_raw_first_temporal_atlas_room_at_one_retained_label_builds_its_actual_selected_visible_product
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
      let x₀ : Q := ⟨i k,kQ⟩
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
      ∃ (N : ActualS1PhysicalTemporalNativeRoom (π∘(Subtype.val : Q→M)) τ V)
        (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
        (F : OpenPartialHomeomorph (ℝ×SpaceModel) Q),
        let a := τ x₀
        let D : Set (SpaceModel×ℝ) := (fun z : SpaceModel×ℝ=>(F (z.2,z.1)).val) ⁻¹' D₀
        N.p=p ∧ N.A=A ∧ (a,0)∈F.source ∧ F (a,0)=x₀∧ F.target⊆U∧
        ContDiffAt ℝ ∞ E.symm (e (π x₀.val)) ∧
        (∃ L' : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel,HasFDerivAt E L'.toContinuousLinearMap (a,0)) ∧
        (∀ z∈E.source,ContDiffAt ℝ ∞ E z) ∧
        (∀ z∈F.source,z∈E.source∧τ (F z)=z.1∧E z=e (π (F z).val)∧
          N.readsArc (fun s=>F (s,z.2)) z.1) ∧
        ActualS1ExactVisibleNativeProductForm D 0 a ∧
        ∀ B : Set (SpaceModel×ℝ),B∈𝓝 (0,a)→
          Nonempty (ActualS1ExactVisibleNativeRectangle D B 0 a) := by
  intro L K i FE Q Qo π πC back k kI kQ τ V A p U Uo US same src τS VS fut X₀ x₀ e g b w β D₀ margin
  let P := π∘(Subtype.val : Q→M)
  obtain ⟨N,E,F,Np,NA,F0,Fz,FU,_,Eis,ED,ES,FR⟩ :=
    H.actualS1_actual_first_temporal_native_room_builds_its_own_labelled_smooth_exact_clock_product
      P τ V A p U Uo US same src τS VS fut x₀ X₀ margin
  let a := τ x₀
  have FR₀ := FR (a,0) F0
  have RP (z : ℝ×SpaceModel) (Z : z∈F.source) : E z=e (π (F z).val) :=
    (FR z Z).2.2.1
  obtain ⟨v,EV,T⟩ :=
    H.actualS1_actual_first_native_room_and_its_same_product_pay_the_genuine_future_written_time_column
      P τ V A p U Uo US same src τS VS fut x₀ X₀ N Np NA F E a 0 F0 Fz RP FR₀.2.2.2 margin
  have U₀ : π x₀.val=k.val.point := back k kQ
  have eP : k.val.point∈e.source := by rw [←U₀]; exact src X₀
  have VT : ChartTimelike g (writtenTime H.timeDirection p) (e k.val.point) v := by
    rw [←U₀]
    exact T
  obtain ⟨C,CD⟩ := ED
  have shape := H.actualS1_actual_first_clock_product_gives_the_exact_visible_native_shape_of_its_own_retained_label
    K i FE Q Qo π πC back k kI kQ A same (US X₀) F E p a 0 v F0 Fz FR₀.1 ES eP RP C CD EV VT
  exact ⟨N,E,F,Np,NA,F0,Fz,FU,Eis,⟨C,CD⟩,ES,FR,shape,shape.small_exact_native_rectangle⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_own_raw_first_temporal_atlas_room_at_one_retained_label_builds_its_actual_selected_visible_product

