import TOD4_TOD5_S1_ACTUAL_THE_SAME_PRODUCT_READS_ALL_PHYSICAL_JETS_AFTER_SWAPPING_THE_SPACE_AND_CLOCK_INPUTS_R2
import TOD4_TOD5_S1_ACTUAL_THE_OPEN_FIRST_SOURCE_SUBTYPE_READS_ITS_VISIBLE_SHAPE_WITHOUT_LEAVING_ITS_TRUE_LABEL_ROOM_R3
import TOD4_TOD5_S1_ACTUAL_EVERY_TRUE_TEMPORAL_PRODUCT_REEXPRESSES_ITS_JET_AT_THE_SAME_ORIGINAL_LABEL_CENTRE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2500000 in
/-- The true smooth first-clock product is used unchanged in
the actual source. After reordering its two coordinates and
writing it at the chart centered at the real retained label,
the same copied DOC has its exact four-case visible geometry. -/
theorem ClassificationInput.actualS1_actual_first_clock_product_gives_the_exact_visible_native_shape_of_its_own_retained_label
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (i : K→M) (_FE : IsEmbedding i)
      (Q : Set M) (_Qo : IsOpen Q) (π : M→M) (_πC : ContinuousOn π Q)
      (_back : ∀ z : K,i z∈Q→π (i z)=z.val.point)
      (k : K) (_kI : k.val∈interior K) (kQ : i k∈Q)
      (A : OpenPartialHomeomorph Q M) (_same : EqOn (π∘(Subtype.val : Q→M)) A A.source)
      (_kA : (⟨i k,kQ⟩ : Q)∈A.source)
      (F : OpenPartialHomeomorph (ℝ×SpaceModel) Q)
      (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
      (p₀ : M) (a : ℝ) (y : SpaceModel) (v : SpaceTimeModel)
      (_c : (a,y)∈F.source) (_cval : F (a,y)=⟨i k,kQ⟩)
      (_CS : (a,y)∈E.source) (_sm : ∀ q∈E.source,ContDiffAt ℝ ∞ E q)
      (_p : k.val.point∈(extChartAt STModel p₀).source)
      (_expr : ∀ q∈F.source,E q=(extChartAt STModel p₀) (π (F q).val))
      (D : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
      (_ED : HasFDerivAt E D.toContinuousLinearMap (a,y))
      (_V : HasDerivAt (fun t=>E (t,y)) v a)
      (_Vtim : ChartTimelike (coordTensor H.g p₀) (writtenTime H.timeDirection p₀)
        ((extChartAt STModel p₀) k.val.point) v),
      let D₀ := Q∩i '' (Subtype.val ⁻¹' (interior K∩{z : L|z.point∈H.outside}))
      ActualS1ExactVisibleNativeProductForm ((fun q : SpaceModel×ℝ=>(F (q.2,q.1)).val) ⁻¹' D₀) y a := by
  intro L K i FE Q Qo π πC back k kI kQ A same kA F E p₀ a y v c cval CS sm pm expr D ED V Vtim D₀
  let q := (y,a)
  let j (w : SpaceModel×ℝ) := (w.2,w.1)
  let G := F∘j
  let e := E∘j
  let e₀ := extChartAt STModel p₀
  let e₁ := extChartAt STModel k.val.point
  have jc : Continuous j := continuous_snd.prodMk continuous_fst
  have F_at : ContinuousAt (F : ℝ×SpaceModel→Q) (j q) :=
    F.continuousOn.continuousAt (F.open_source.mem_nhds (show j q∈F.source from c))
  have j_at : ContinuousAt j q := jc.continuousAt
  have Gc : ContinuousAt G q := F_at.comp j_at
  have gval : G q=⟨i k,kQ⟩ := cval
  have πG : ContinuousAt ((π∘(Subtype.val : Q→M))∘G) q :=
    (continuousOn_iff_continuous_domRestrict.mp πC).continuousAt.comp Gc
  have πq : π (G q).val=k.val.point := by rw [gval,back k kQ]
  have cen : e q=e₀ k.val.point := (expr (a,y) c).trans (congrArg e₀ πq)
  have SS : ∀ᶠ w in 𝓝 (a,y),ContDiffAt ℝ ∞ E w := (E.open_source.eventually_mem CS).mono sm
  obtain ⟨eS,eSur,eV⟩ :=
    actualS1_same_true_time_first_product_has_the_same_future_jet_and_full_rank_in_space_first_coordinates
      E a y SS D ED v V
  have vt : ChartTimelike (coordTensor H.g p₀) (writtenTime H.timeDirection p₀)
      (e₀ k.val.point) (fderiv ℝ e q (0,1)) := by
    change ChartTimelike (coordTensor H.g p₀) (writtenTime H.timeDirection p₀)
      (e₀ k.val.point) (fderiv ℝ (fun w : SpaceModel×ℝ=>E (w.2,w.1)) (y,a) (0,1))
    rw [eV]
    exact Vtim
  obtain ⟨E₀,S,R,C,merge⟩ :=
    H.actualS1_same_true_temporal_product_recharts_its_full_and_future_physical_jet_at_the_receiving_original_label_center
      p₀ k.val.point pm e y a cen eS eSur vt
  have nearF : ∀ᶠ w in 𝓝 q,j w∈F.source :=
    jc.continuousAt.tendsto.eventually (F.open_source.mem_nhds c)
  have nearChart : ∀ᶠ w in 𝓝 q,π (G w).val∈e₀.source := by
    have n : ((π∘(Subtype.val : Q→M))∘G) q∈e₀.source := by
      change π (G q).val∈e₀.source
      rwa [πq]
    exact πG.tendsto.eventually ((isOpen_extChartAt_source p₀).mem_nhds n)
  have sameRead : ∀ᶠ w in 𝓝 q,π (G w).val=e₁.symm ((H.rechart p₀ k.val.point∘e) w) := by
    filter_upwards [nearF,nearChart,merge] with w FS X Y
    have P : e w=e₀ (π (G w).val) := expr (j w) FS
    change e₁.symm ((H.rechart p₀ k.val.point∘e) w)=e₀.symm (e w) at Y
    rw [Y,P,e₀.left_inv X]
  exact H.actualS1_first_copied_open_source_subtype_keeps_the_same_exact_visible_native_label_germ
    K i FE Q Qo π πC back k kI kQ A same kA G y a gval Gc
    (H.rechart p₀ k.val.point∘e) E₀ S R C sameRead

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_first_clock_product_gives_the_exact_visible_native_shape_of_its_own_retained_label

