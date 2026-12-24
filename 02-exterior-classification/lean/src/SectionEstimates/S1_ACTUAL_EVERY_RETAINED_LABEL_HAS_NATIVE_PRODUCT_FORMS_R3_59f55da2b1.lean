import TOD4_TOD5_S1_ACTUAL_EVERY_SELECTED_PHYSICAL_CORNER_READS_ITS_GENUINE_VISIBLE_WEDGE_IN_ANY_TRUE_FUTURE_TEMPORAL_PRODUCT_R3
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_ORDINARY_PAST_SHEET_HAS_ITS_EXACT_LOWER_HEIGHT_IN_THE_SAME_ORIGINAL_FUTURE_TEMPORAL_PRODUCT_R5
import TOD4_TOD5_S1_ACTUAL_ORDINARY_HORIZON_LABEL_IS_THE_FULL_ORIGINAL_EXTERIOR_GERM_R2
import TOD4_TOD5_S1_ACTUAL_ANY_RAW_SELECTED_LABEL_GIVES_ITS_OWN_PHYSICAL_SIDE_RECOVERY_IN_THE_FIRST_TEMPORAL_COPY_R3
import TOD6_HORIZON_ACTUAL_SEPARATED_INTERIOR_CANONICAL_GERM_R3

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section

/-- Local possible geometries of the actually selected visible
spacetime side in one fixed future temporal product. The ordinary
and interior cases have no second physical surface, and no artificial
time cap has been introduced in this germ. -/
inductive Tod4.ActualS1ExactVisibleNativeProductForm
    (D : Set (SpaceModel×ℝ)) (p : SpaceModel) (a : ℝ) : Prop
  | interior (reads : ∀ᶠ q in 𝓝 (p,a),q∈D)
  | future (h : SpaceModel→ℝ) (center : h p=a)
      (smooth : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ h y)
      (reads : ∀ᶠ q in 𝓝 (p,a),q∈D↔q.2<h q.1)
  | past (h : SpaceModel→ℝ) (center : h p=a)
      (smooth : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ h y)
      (reads : ∀ᶠ q in 𝓝 (p,a),q∈D↔h q.1<q.2)
  | corner (lo hi : SpaceModel→ℝ) (lc : lo p=a) (hc : hi p=a)
      (ls : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ lo y)
      (hs : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ hi y)
      (gap : ∀ᶠ y in 𝓝 p,fderiv ℝ (hi-lo) y≠0)
      (reads : ∀ᶠ q in 𝓝 (p,a),q∈D↔lo q.1<q.2∧q.2<hi q.1)

theorem Tod4.ActualS1ExactVisibleNativeProductForm.congr
    {D E : Set (SpaceModel×ℝ)} {p : SpaceModel} {a : ℝ}
    (Dform : ActualS1ExactVisibleNativeProductForm D p a)
    (eq : ∀ᶠ q in 𝓝 (p,a),q∈E↔q∈D) :
    ActualS1ExactVisibleNativeProductForm E p a := by
  cases Dform with
  | interior R =>
    exact .interior ((eq.and R).mono fun _ X=>X.1.mpr X.2)
  | future h h₀ hs R =>
    exact .future h h₀ hs ((eq.and R).mono fun _ X=>X.1.trans X.2)
  | past h h₀ hs R =>
    exact .past h h₀ hs ((eq.and R).mono fun _ X=>X.1.trans X.2)
  | corner lo hi l₀ h₀ ls hs gap R =>
    exact .corner lo hi l₀ h₀ ls hs gap ((eq.and R).mono fun _ X=>X.1.trans X.2)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 2300000 in
/-- All four genuine local visible shapes start from the raw selected
label and the same future physical product. The corner in particular
does not replace the selected side by the whole ambient DOC. -/
theorem ClassificationInput.actualS1_every_original_label_has_exactly_its_own_interior_ordinary_or_corner_form_in_one_future_native_product
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (e : SpaceModel×ℝ→SpaceTimeModel) (p : SpaceModel) (a : ℝ)
    (center : e (p,a)=(extChartAt STModel l.point) l.point)
    (es : ∀ᶠ w in 𝓝 (p,a),ContDiffAt ℝ ∞ e w)
    (esur : Surjective (fderiv ℝ e (p,a)))
    (et : ChartTimelike (coordTensor H.g l.point) (writtenTime H.timeDirection l.point)
      (e (p,a)) (fderiv ℝ e (p,a) (0,1))) :
    ∃ side : Set M,IsOpen side∧side⊆H.outside∧l.germ=𝓝[side] l.point∧
      ActualS1ExactVisibleNativeProductForm
        ((fun q=>(extChartAt STModel l.point).symm (e q)) ⁻¹' side) p a := by
  let m := l.point
  let E := extChartAt STModel m
  let b := fun q=>E.symm (e q)
  have tm : b (p,a)=m := by change E.symm (e (p,a))=m; rw [center,E.left_inv (mem_extChartAt_source m)]
  have V : ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m)
      (E m) (fderiv ℝ e (p,a) (0,1)) := by
    rw [←center]
    exact et
  have product (r ρ : ℝ) (r₀ : 0<r) (ρ₀ : 0<ρ) :
      ∀ᶠ q in 𝓝 (p,a),q∈ball p r×ˢIoo (a-ρ) (a+ρ) := by
    have T : a∈Ioo (a-ρ) (a+ρ) := ⟨by linarith only [ρ₀],by linarith only [ρ₀]⟩
    exact (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self r₀,T⟩
  have smooth (h : SpaceModel→ℝ) (r : ℝ) (r₀ : 0<r) (S : ContDiffOn ℝ ∞ h (ball p r)) :
      ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ h y :=
    (isOpen_ball.eventually_mem (mem_ball_self r₀)).mono fun _ Y=>S.contDiffAt (isOpen_ball.mem_nhds Y)
  by_cases O : m∈H.outside
  · have c : ContinuousAt b (p,a) := by
      have eQ : e (p,a)∈E.target := by
        rw [center]
        exact E.map_source (mem_extChartAt_source m)
      exact ((continuousOn_extChartAt_symm m).continuousAt ((isOpen_extChartAt_target m).mem_nhds eQ)).comp
        (es.self_of_nhds.continuousAt)
    have N : 𝓝[H.outside] m=𝓝 m := by
      apply le_antisymm nhdsWithin_le_nhds
      exact le_inf le_rfl (Filter.le_principal_iff.mpr (H.actualOutside_isOpen.mem_nhds O))
    have ge : l.germ=𝓝[H.outside] m :=
      (original_exterior_interior_all_label_filters_are_actual_nhds H.outside l O).trans N.symm
    have hit : ∀ᶠ q in 𝓝 (p,a),b q∈H.outside := by
      apply c.tendsto.eventually
      rw [tm]
      exact H.actualOutside_isOpen.mem_nhds O
    exact ⟨H.outside,H.actualOutside_isOpen,Subset.rfl,ge,.interior hit⟩
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  let F := chronoFuture H.g H.timeDirection H.saturatedEnd
  have cap : H.outside=P∩F := rfl
  have hm := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have mcP : m∈closure P := closure_mono (by rw [cap]; exact inter_subset_left) hm
  have mcF : m∈closure F := closure_mono (by rw [cap]; exact inter_subset_right) hm
  by_cases MP : m∈P
  · have MF : m∉F := fun T=>O (cap.symm ▸ ⟨MP,T⟩)
    have Hm : m∈H.HminusClosed := ⟨mcF,fun W=>MF (interior_subset W)⟩
    have G := H.actualS1_each_true_ordinary_label_is_full_exterior_germ (Or.inr ⟨Hm,MP⟩) l rfl
    obtain ⟨h,d,h₀,d₀,R⟩ := H.actualS1_original_ordinary_past_sheet_owns_its_true_smooth_lower_height_in_same_future_product
      m Hm MP e p a center es V
    obtain ⟨r,r₀,hs,read⟩ := R d ⟨d₀,le_rfl⟩
    refine ⟨H.outside,H.actualOutside_isOpen,Subset.rfl,G,.past h h₀ (smooth h r r₀ hs) ?_⟩
    exact (product r d r₀ d₀).mono fun q Q=>(read q.1 Q.1).2 q.2 Q.2
  by_cases MF : m∈F
  · have Hp : m∈H.HplusClosed := ⟨mcP,fun W=>MP (interior_subset W)⟩
    have G := H.actualS1_each_true_ordinary_label_is_full_exterior_germ (Or.inl ⟨Hp,MF⟩) l rfl
    obtain ⟨h,d,h₀,d₀,R⟩ := H.actualS1_original_ordinary_future_sheet_owns_its_true_smooth_upper_height_in_new_future_product
      m Hp MF e p a center es V
    obtain ⟨r,r₀,hs,read⟩ := R d ⟨d₀,le_rfl⟩
    refine ⟨H.outside,H.actualOutside_isOpen,Subset.rfl,G,.future h h₀ (smooth h r r₀ hs) ?_⟩
    exact (product r d r₀ d₀).mono fun q Q=>(read q.1 Q.1).2 q.2 Q.2
  have Hp : m∈H.HplusClosed := ⟨mcP,fun W=>MP (interior_subset W)⟩
  have Hm : m∈H.HminusClosed := ⟨mcF,fun W=>MF (interior_subset W)⟩
  obtain ⟨side,So,SD,G,lo,hi,r,d,l₀,h₀,r₀,d₀,ls,hs,gap,read⟩ :=
    H.actualS1_original_selected_corner_has_its_own_visible_base_and_true_heights_in_any_future_temporal_product
      l Hp Hm e p a center es esur V
  refine ⟨side,So,SD,G,.corner lo hi l₀ h₀ (smooth lo r r₀ ls) (smooth hi r r₀ hs)
    ((isOpen_ball.eventually_mem (mem_ball_self r₀)).mono fun _ Y=>gap _ Y) ?_⟩
  exact (product r d r₀ d₀).mono fun q Q=>(read q.1 Q.1).2.2.1 q.2 Q.2

end
end EMClassification
#print axioms EMClassification.Tod4.ActualS1ExactVisibleNativeProductForm.congr
#print axioms EMClassification.ClassificationInput.actualS1_every_original_label_has_exactly_its_own_interior_ordinary_or_corner_form_in_one_future_native_product

