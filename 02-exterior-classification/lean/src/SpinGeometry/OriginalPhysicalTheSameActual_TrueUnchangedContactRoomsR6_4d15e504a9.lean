import C30RSeatSpin.OriginalPhysicalTheSameStationaryErnstScalarIsJointlyContinuousOnTheTrueQuotientAndReadsEveryActualRetainedTimeR4
import C30RTod5TheOriginalComparisonCoreClosesContactOnItsOwnFilledChartsAndGenuineRimLapsesR3

/-! The unchanged physical contact room takes its scalar, time chart and
tensor from the same genuinely retained positive page.  Native stationarity
is used only to read the same tensor at all levels of that one chart. -/
namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem exact_source_event_stays_in_the_original_outside
    (D : RestActualOriginalPhysicalEndReceipt H τ) (p : C30RBase H) (z : SpaceTimeModel) :
    c30rSourceRoom D p z∈H.outside := by
  unfold c30rSourceRoom
  exact (D.product _).property

private theorem same_retained_filling_row
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (b : B) (a : ℝ) (y : SpaceModel) :
    (F.nativeSharp s).metricAt 0 b (actualAxisRepack.symm (a,y))=F.G s b y := by
  have read : (F.nativeSharp s).metricAt 0 b (actualAxisRepack.symm (a,y))=
      (F.nativeSharp s).metricAt 0 b (actualFillingNativeADMRead b y) := by
    unfold ActualFillingNativeADMAtlas.metricAt actualFillingNativeADMRead
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact read.trans (F.nativeSharpReadsAllOriginalMetricSlots s 0 b y)

theorem c30rTod2_the_same_registered_positive_source_center_pays_its_literal_unchanged_contact_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph (C30RBase H) B)
    (s : ℝ) (p : C30RBase H) (pP : p∈P.source)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1) :
    letI := H.actualOrbitChartedSpace
    let E := extChartAt CutModel p
    (∀ q∈P.source,q∈E.source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=E q ∧
        ∀ a : ℝ, (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (a,E q))=
          c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (a,E q))) →
    C30RTod5TrueUnchangedComparisonRoom D Q F
      (fun a b=>c30rTod2OriginalStationaryComparisonL D Q a (P.symm b)) s (P p) := by
  letI := H.actualOrbitChartedSpace
  intro E kept
  let j := A.chart (P p)
  let V := E.target ∩ E.symm ⁻¹' P.source
  have Op : IsOpen V :=
    (continuousOn_extChartAt_symm (I:=CutModel) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I:=CutModel) p) P.open_source
  have pE : p∈E.source := mem_extChartAt_source p
  have EC : E p∈V := ⟨E.map_source pE,by
    change E.symm (E p)∈P.source
    rw [E.left_inv pE]
    exact pP⟩
  have cj : j (P p)=E p := (kept p pP pE).2.1
  have read (y : SpaceModel) (Y : y∈V) :
      P (E.symm y)∈j.source ∧ j (P (E.symm y))=y ∧
      ∀ a : ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (a,y))=
        c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (a,y)) := by
    have r := kept (E.symm y) Y.2 (E.map_target Y.1)
    change P (E.symm y)∈j.source ∧ j (P (E.symm y))=E (E.symm y) ∧
      ∀ a : ℝ,(F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (a,E (E.symm y)))=
        c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (a,E (E.symm y))) at r
    rwa [E.right_inv Y.1] at r
  have Vj (y : SpaceModel) (Y : y∈V) : y∈j.target :=
    (read y Y).2.1 ▸ j.map_source (read y Y).1
  refine ⟨p,V,Op,cj.symm ▸ EC,Vj,?_⟩
  intro y Y a
  let z := actualAxisRepack.symm (a,y)
  have Z : c30rInsideSource H p z := by
    change (actualAxisRepack (actualAxisRepack.symm (a,y))).2∈E.target
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using Y.1
  have evt : c30rSourceRoom D p z∈H.outside := exact_source_event_stays_in_the_original_outside D p z
  have mt : F.G s (P p) y=c30rGSharpFromOriginal D Q p s z :=
    (same_retained_filling_row A F s (P p) a y).symm.trans ((read y Y).2.2 a)
  have js : j.symm y=P (E.symm y) :=
    (congrArg (j.symm : SpaceModel→B) (read y Y).2.1).symm.trans (j.left_inv (read y Y).1)
  refine ⟨Z,raw _ evt,mt,?_⟩
  have vv : P.symm (j.symm y)=E.symm y :=
    (congrArg (P.symm : B→C30RBase H) js).trans (P.left_inv Y.2)
  change c30rTod2OriginalStationaryComparisonL D Q s (P.symm (j.symm y))=c30rSourceL D Q p s z
  rw [vv]
  exact c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
    D Q p s a y Y.1

theorem c30rTod2_raw_norm_bound_in_the_original_DOC_is_the_very_same_bound_at_each_base_origin
    (D : RestActualOriginalPhysicalEndReceipt H τ) (raw : ∀ x∈H.outside,c30rOriginalF H x<1)
    (q : C30RBase H) : c30rOldKillingNormAtBase D q<1 := by
  let z := c30rBaseOrigin H q
  let x := c30rSourceRoom D q z
  have hx : x∈H.outside := exact_source_event_stays_in_the_original_outside D q z
  exact raw x hx

/-- Continuity is transported by the same page inverse in each product
coordinate; the tight positivity is inherited from that original quotient
field. The proof uses the actual base-origin form of its original f bound. -/
theorem c30rTod2_the_original_L_pulled_to_the_same_actual_retained_page_is_positive_and_jointly_continuous
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (P : OpenPartialHomeomorph (C30RBase H) B) (J : Set ℝ) (JS : J⊆Icc (0:ℝ) 1)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1) :
    ContinuousOn (fun z : ℝ×B=>c30rTod2OriginalStationaryComparisonL D Q z.1 (P.symm z.2))
      (J×ˢP.target) ∧
    (∀ s∈J,∀ x∈P.target,0<c30rTod2OriginalStationaryComparisonL D Q s (P.symm x)) := by
  let S₀ : Set (ℝ×B) := J×ˢP.target
  let V₀ : Set (ℝ×C30RBase H) := Icc (0:ℝ) 1×ˢ(univ : Set (C30RBase H))
  let f₁ : ℝ×B→ℝ := Prod.fst
  let f₂ : ℝ×B→C30RBase H := fun z=>P.symm z.2
  let f : ℝ×B→ℝ×C30RBase H := fun z=>(f₁ z,f₂ z)
  let R : ℝ×C30RBase H→ℝ := fun z=>c30rTod2OriginalStationaryComparisonL D Q z.1 z.2
  have pξ : MapsTo (Prod.snd : ℝ×B→B) S₀ P.target := fun z Z=>Z.2
  have pC : ContinuousOn (Prod.snd : ℝ×B→B) S₀ := continuous_snd.continuousOn
  have pI : ContinuousOn (P.symm : B→C30RBase H) P.target := P.continuousOn_symm
  have C₁ : ContinuousOn f₁ S₀ := continuous_fst.continuousOn
  have C₂ : ContinuousOn f₂ S₀ := pI.comp pC pξ
  have Cf : ContinuousOn f S₀ := C₁.prodMk C₂
  have Mf : MapsTo f S₀ V₀ := fun z Z=>⟨JS Z.1,mem_univ _⟩
  have old : ContinuousOn R V₀ ∧ (∀ s∈Icc (0:ℝ) 1,∀ q,0<c30rTod2OriginalStationaryComparisonL D Q s q) :=
    c30rTod2_the_unchanged_original_quotient_owns_its_joint_positive_stationary_comparison_scalar D Q
      (c30rTod2_raw_norm_bound_in_the_original_DOC_is_the_very_same_bound_at_each_base_origin D raw)
  have out : ContinuousOn (R∘f) S₀ := old.1.comp Cf Mf
  exact ⟨out,fun s sJ b _=>old.2 s (JS sJ) (P.symm b)⟩

/-- A centered point on the same page reads its literal original
coefficient at the same physical source origin. -/
theorem c30rTod2_the_original_L_on_the_actual_filled_point_is_its_same_centered_source_value
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (P : OpenPartialHomeomorph (C30RBase H) B) (s : ℝ) (p : C30RBase H) (pP : p∈P.source) :
    c30rTod2OriginalStationaryComparisonL D Q s (P.symm (P p))=
      c30rSourceL D Q p s (c30rBaseOrigin H p) := by
  letI := H.actualOrbitChartedSpace
  let E := extChartAt CutModel p
  have pE : p∈E.source := mem_extChartAt_source p
  have same : c30rTod2OriginalStationaryComparisonL D Q s (E.symm (E p))=
      c30rSourceL D Q p s (c30rBaseOrigin H p) :=
    c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
      D Q p s 0 (E p) (E.map_source pE)
  exact (congrArg (c30rTod2OriginalStationaryComparisonL D Q s)
      ((P.left_inv pP).trans (E.left_inv pE).symm)).trans same

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_registered_positive_source_center_pays_its_literal_unchanged_contact_room
#print axioms EMClassification.Tod4.c30rTod2_the_original_L_pulled_to_the_same_actual_retained_page_is_positive_and_jointly_continuous
#print axioms EMClassification.Tod4.c30rTod2_the_original_L_on_the_actual_filled_point_is_its_same_centered_source_value
