import TOD6_OTHER_END_ACTUAL_SMALL_ANGLE_ORIGINAL_CORNER_HAS_BILATERAL_PHYSICAL_ARCLENGTH_CHART_R2
import TOD6_OTHER_END_ACTUAL_CLOSE_BOTH_ORIGINAL_HORIZONS_ALONG_WHOLE_CONTINUOUSLY_MARKED_ARC
import TOD6_OTHER_END_ACTUAL_ALL_NEAR_RETAINED_TRUE_CORNERS_LIE_IN_THE_SAME_ZERO_CURVE_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- One actual unit-arclength chart on the labelled corner (rather than
separate charts for the speed, the side label and the zero set).
All nearby retained ends with this germ are represented in this chart. -/
theorem OriginalKIDEndContext.other_end_actual_original_corner_has_one_bilateral_smooth_clock_on_its_own_marked_locus
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w)<1 →
      ∃ (γ : ℝ → SpaceModel) (clock : SpaceModel → ℝ)
        (L : SpaceModel → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
        γ 0=B.c.x ∧ clock B.c.x=0 ∧ L B.c.x=B.c.l ∧
        ContDiffAt ℝ ∞ γ 0 ∧ ContDiffAt ℝ ∞ clock B.c.x ∧
        (∀ᶠ t in 𝓝 0, clock (γ t)=t ∧ B.f (γ t)=0 ∧ B.g (γ t)=0 ∧ ContinuousAt (L ∘ γ) t ∧
          (L (γ t)).point=Q.selectedEnd.ι (γ t) ∧ (L (γ t)).germ=𝓝[B.A] (Q.selectedEnd.ι (γ t)) ∧
          (L (γ t)).point ∉ Q.raw.outside ∧ L (γ t) ∈ closure {k | ∃ q∈Q.raw.cutComponent x₀,q.val=k.point} ∧
          (L (γ t)).point ∈ Q.raw.HplusClosed ∧ (L (γ t)).point ∈ Q.raw.HminusClosed ∧
          Q.raw.otherEndActualCutBilinear Q.selectedEnd (γ t) (deriv γ t) (deriv γ t)=1) ∧
        ∀ᶠ y in 𝓝 B.c.x, ∀ C : OtherEndOriginalCornerSheetRoom Q x₀ s,
          C.c.x=y → C.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι y) →
          Q.raw.otherEndActualCutBilinear Q.selectedEnd C.c.x (C.c.v-C.c.w) (C.c.v-C.c.w)<1 →
          γ (clock y)=y ∧ L y=C.c.l := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨a,ha,hArc⟩ := Q.other_end_actual_real_original_corner_has_a_bilateral_unit_speed_chart_of_the_same_zero_set
  obtain ⟨b,_,hMark⟩ := Q.other_end_actual_true_angle_arc_carries_one_continuous_original_label_on_a_whole_neighborhood
  obtain ⟨d,_,hReverse⟩ := Q.other_end_actual_every_near_retained_original_corner_is_a_double_zero_of_this_same_sheet_room
  let R := max (max a b) d
  refine ⟨R,ha.trans ((le_max_left a b).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX hSm
  obtain ⟨γ,g,hx,h0,hγ,hg,hY,hT⟩ := hArc x₀ s B (((le_max_left a b).trans (le_max_left _ _)).trans_lt hX) hSm
  obtain ⟨L,hl,hLC,hL⟩ := hMark x₀ s B (((le_max_right a b).trans (le_max_left _ _)).trans_lt hX) hSm
  have hRev := hReverse x₀ s B ((le_max_right _ _).trans_lt hX) hSm
  have hMap : Tendsto γ (𝓝 0) (𝓝 B.c.x) := hx ▸ hγ.continuousAt.tendsto
  have hγ₁ : ContDiffAt ℝ 1 γ 0 := hγ.of_le (by simp)
  have hC : ∀ᶠ t in 𝓝 0, ContinuousAt γ t :=
    (hγ₁.eventually (by decide)).mono (fun _ h => h.continuousAt)
  refine ⟨γ,g,L,hx,h0,hl,hγ,hg,?_,?_⟩
  · filter_upwards [hT,hMap.eventually hLC,hMap.eventually hL,hC] with t ht h₁ h₂ h₃
    obtain ⟨hTime,hf,hz,v,hV,hUnit⟩ := ht
    obtain ⟨hP,hG,ho,hCl,hPlus,hMinus⟩ := h₂ hf hz
    refine ⟨hTime,hf,hz,h₁.comp h₃,hP,hG,ho,hCl,hPlus,hMinus,?_⟩
    rw [Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric,hV.deriv]
    exact hUnit
  · filter_upwards [hY,hRev,hL] with y hy hR' hML
    intro C hc hG hS
    obtain ⟨hf,hg'⟩ := hR' C hc hG hS
    obtain ⟨hm,hgerm,_,_,_,_⟩ := hML hf hg'
    have hPt : (L y).point=C.c.l.point := hm.trans (C.c.marked.trans (congrArg Q.selectedEnd.ι hc)).symm
    have hGr : (L y).germ=C.c.l.germ := hgerm.trans hG.symm
    have hEq {j k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)}
        (h : j.point=k.point) (h' : j.germ=k.germ) : j=k := by
      cases j with
      | mk p l hl =>
        cases k with
        | mk q n hn =>
          change p=q at h; change l=n at h'
          subst q; subst n; rfl
    exact ⟨hy.mp ⟨hf,hg'⟩,hEq hPt hGr⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_original_corner_has_one_bilateral_smooth_clock_on_its_own_marked_locus
