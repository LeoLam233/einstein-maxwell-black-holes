import TOD4_TOD5_S1_ACTUAL_THE_LIFTED_TRUE_PRODUCT_READS_ITS_OWN_EXACT_VISIBLE_INTERIOR_SINGLE_OR_CORNER_GERM_R3
import TOD4_TOD5_S1_ACTUAL_THE_FIRST_COPIED_OPEN_EXTERIOR_PROJECTS_AS_ONE_TRUE_OPEN_EMBEDDING_INTO_THE_ORIGINAL_DOC_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2000000 in
/-- The lifted first-clock products live in the open subtype
of the first copied source. Its original physical inverse is
still the same label-wise partial homeomorphism when extended
to that open subset in the ambient charted space. This reads
the four visible forms directly in the subtype where the true
flow and short quotient actually live. -/
theorem ClassificationInput.actualS1_first_copied_open_source_subtype_keeps_the_same_exact_visible_native_label_germ
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (i : K→M) (_FE : IsEmbedding i)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M) (_πC : ContinuousOn π Q)
      (_back : ∀ z : K,i z∈Q→π (i z)=z.val.point)
      (k : K) (_kI : k.val∈interior K) (kQ : i k∈Q)
      (A : OpenPartialHomeomorph Q M)
      (_same : EqOn (π∘(Subtype.val : Q→M)) A A.source)
      (_kA : (⟨i k,kQ⟩ : Q)∈A.source)
      (F : SpaceModel×ℝ→Q) (p : SpaceModel) (a : ℝ)
      (_center : F (p,a)=⟨i k,kQ⟩) (_FC : ContinuousAt F (p,a))
      (e : SpaceModel×ℝ→SpaceTimeModel)
      (_e₀ : e (p,a)=(extChartAt STModel k.val.point) k.val.point)
      (_es : ∀ᶠ w in 𝓝 (p,a),ContDiffAt ℝ ∞ e w)
      (_esur : Surjective (fderiv ℝ e (p,a)))
      (_et : ChartTimelike (coordTensor H.g k.val.point) (writtenTime H.timeDirection k.val.point)
        (e (p,a)) (fderiv ℝ e (p,a) (0,1)))
      (_express : ∀ᶠ q in 𝓝 (p,a),π (F q).val=(extChartAt STModel k.val.point).symm (e q)),
      let D₀ := Q∩i '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      ActualS1ExactVisibleNativeProductForm ((Subtype.val∘F) ⁻¹' D₀) p a := by
  intro L K i FE Q Qo π πC back k kI kQ A same kA F p a center FC e e₀ es esur et express D₀
  let _ : Nonempty Q := ⟨⟨i k,kQ⟩⟩
  let j := Qo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Q→M)
  let B := j.symm.trans A
  let u : Q := ⟨i k,kQ⟩
  have readj (x : Q) : j x=x.val :=
    congr_fun (Qo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : Q→M)) x
  have uS : u∈j.source := mem_univ u
  have uV : j u=i k := readj u
  have kB : i k∈B.source := by
    rw [←uV]
    refine ⟨j.map_source uS,?_⟩
    change j.symm (j u)∈A.source
    rw [j.left_inv uS]
    exact kA
  have sameB : EqOn π B B.source := by
    intro x X
    have e : (j.symm x).val=x := (readj (j.symm x)).symm.trans (j.right_inv X.1)
    have s := same (show j.symm x∈A.source from X.2)
    change π (j.symm x).val=A (j.symm x) at s
    rw [e] at s
    exact s
  obtain ⟨side,_,_,G,shape⟩ :=
    H.actualS1_every_original_label_has_exactly_its_own_interior_ordinary_or_corner_form_in_one_future_native_product
      k.val e p a e₀ es esur et
  have T : Tendsto ((Subtype.val : Q→M)∘F) (𝓝 (p,a)) (𝓝 (i k)) := by
    have fc' : ContinuousAt ((Subtype.val : Q→M)∘F) (p,a) := continuous_subtype_val.continuousAt.comp FC
    have E : ((Subtype.val : Q→M)∘F) (p,a)=i k := congrArg (Subtype.val : Q→M) center
    rw [←E]
    exact fc'.tendsto
  have exactRead :=
    H.actualS1_first_copy_detects_any_true_physical_representative_of_the_same_raw_original_label
      K i FE Q Qo π πC back B sameB k kI kQ kB side G
  apply shape.congr
  filter_upwards [T.eventually exactRead,express] with q R E
  change (F q).val∈D₀↔(extChartAt STModel k.val.point).symm (e q)∈side
  have W : (F q).val∈D₀ ↔ π (F q).val∈side := R.2
  rw [E] at W
  exact W

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_first_copied_open_source_subtype_keeps_the_same_exact_visible_native_label_germ

