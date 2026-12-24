import TOD4_TOD5_S1_ACTUAL_EVERY_RETAINED_LABEL_HAS_ITS_OWN_EXACT_ONE_OF_FOUR_VISIBLE_NATIVE_PRODUCT_FORMS_R3

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 1800000 in
/-- The zero-, one-, or two-face local geometry is attached
to membership in the actual copied DOC of the first thickening.
It is not guessed from the ambient projection at multiply
labelled corners. The physical product is the coordinate
expression of this very same chosen native lifted product. -/
theorem ClassificationInput.actualS1_copied_DOC_exact_native_visible_form_is_read_in_its_own_original_labelled_true_product
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (f : K→M) (_FE : IsEmbedding f)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M) (_πC : ContinuousOn π Q)
      (_back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
      (A : OpenPartialHomeomorph M M) (_same : EqOn π A A.source)
      (k : K) (_kI : k.val∈interior K) (_kQ : f k∈Q) (_kA : f k∈A.source)
      (F : OpenPartialHomeomorph (SpaceModel×ℝ) M) (p : SpaceModel) (a : ℝ)
      (_Fq : (p,a)∈F.source) (_Fc : F (p,a)=f k)
      (e : SpaceModel×ℝ→SpaceTimeModel)
      (_e₀ : e (p,a)=(extChartAt STModel k.val.point) k.val.point)
      (_es : ∀ᶠ w in 𝓝 (p,a),ContDiffAt ℝ ∞ e w)
      (_esur : Surjective (fderiv ℝ e (p,a)))
      (_et : ChartTimelike (coordTensor H.g k.val.point) (writtenTime H.timeDirection k.val.point)
        (e (p,a)) (fderiv ℝ e (p,a) (0,1)))
      (_express : ∀ᶠ q in 𝓝 (p,a),π (F q)=(extChartAt STModel k.val.point).symm (e q)),
      let D₀ := Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      ActualS1ExactVisibleNativeProductForm (F ⁻¹' D₀) p a := by
  intro L K f FE Q Qo π πC back A same k kI kQ kA F p a Fq Fc e e₀ es esur et express D₀
  obtain ⟨side,_,_,G,shape⟩ :=
    H.actualS1_every_original_label_has_exactly_its_own_interior_ordinary_or_corner_form_in_one_future_native_product
      k.val e p a e₀ es esur et
  have C : ContinuousAt F (p,a) := F.continuousOn.continuousAt (F.open_source.mem_nhds Fq)
  have T : Tendsto F (𝓝 (p,a)) (𝓝 (f k)) := by rw [←Fc]; exact C.tendsto
  have exactRead := H.actualS1_first_copy_detects_any_true_physical_representative_of_the_same_raw_original_label
    K f FE Q Qo π πC back A same k kI kQ kA side G
  apply shape.congr
  filter_upwards [T.eventually exactRead,express] with q R E
  change F q∈D₀↔(extChartAt STModel k.val.point).symm (e q)∈side
  exact R.2.trans (by rw [E])

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_copied_DOC_exact_native_visible_form_is_read_in_its_own_original_labelled_true_product

