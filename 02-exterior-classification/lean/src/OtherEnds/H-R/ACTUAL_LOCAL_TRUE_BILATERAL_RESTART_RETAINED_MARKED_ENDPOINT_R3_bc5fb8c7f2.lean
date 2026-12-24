import TOD6_OTHER_END_ACTUAL_ONE_BILATERAL_UNIT_ARC_CLOCK_ON_THE_ENTIRE_RETAINED_MARKED_LOCUS_R3
import TOD6_OTHER_END_ACTUAL_INTRINSIC_MARKED_UNIT_ARC_STAYS_IN_BOTH_FIXED_ORIGINAL_SHEETS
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


/-- Local restart with true arc data and no chosen orientation. Inside
the verified coalescing region, the projected bounded-time chart has
two actual unit continuations and reads every nearby original endpoint. -/
theorem OriginalKIDEndContext.other_end_actual_remote_corner_has_one_intrinsic_bilateral_restart_chart
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ (x₀ : Q.raw.outside) (A b : ℝ),
      (∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s, b<‖D.c.x‖ →
        Q.raw.otherEndActualCutBilinear Q.selectedEnd D.c.x (D.c.v-D.c.w) (D.c.v-D.c.w)<1) →
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, max R (max A b)<‖B.c.x‖ →
      ∃ (γ : ℝ→SpaceModel) (clock : SpaceModel→ℝ)
        (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
        γ 0=B.c.x ∧ clock B.c.x=0 ∧ l 0=B.c.l ∧
        ContDiffAt ℝ ∞ γ 0 ∧ ContDiffAt ℝ ∞ clock B.c.x ∧
        (∀ᶠ t in 𝓝 0, clock (γ t)=t ∧ OtherEndOriginalSmallMarkedArcAt Q x₀ s A γ l t) ∧
        ∀ᶠ p in 𝓝 (B.c.x,B.c.l), ∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s,
          D.c.x=p.1 → D.c.l=p.2 →
          γ (clock p.1)=p.1 ∧ l (clock p.1)=p.2 := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨a,ha,hChart⟩ := Q.other_end_actual_original_corner_has_one_bilateral_smooth_clock_on_its_own_marked_locus
  obtain ⟨r,_,hRoom⟩ := Q.other_end_actual_chosen_component_corner_has_one_signed_sheet_and_eigenrow_room s hs
  let R := max a r
  refine ⟨R,ha.trans (le_max_left _ _),?_⟩
  intro x₀ A b hCo B hX
  let S₁ := max R (max A b)
  have hRX : R<‖B.c.x‖ := (le_max_left _ _).trans_lt hX
  have hb : b < ‖B.c.x‖ := ((le_max_right A b).trans (le_max_right R _)).trans_lt hX
  obtain ⟨γ,g,L,hx,hg,hl,hγ,hCg,hT,hRev⟩ :=
    hChart x₀ s B ((le_max_left a r).trans_lt hRX) (hCo B hb)
  let l := L ∘ γ
  have hMap : Tendsto γ (𝓝 0) (𝓝 B.c.x) := by simpa only [hx] using hγ.continuousAt.tendsto
  have hFar : ∀ᶠ y in 𝓝 B.c.x, S₁ < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hX
  have hTrue : ∀ᶠ t in 𝓝 0, A<‖γ t‖ ∧ Q.raw.otherEndActualCutBilinear Q.selectedEnd (γ t) (deriv γ t) (deriv γ t)=1 ∧
    ∃ D : OtherEndOriginalCornerSheetRoom Q x₀ s, D.c.x=γ t ∧ D.c.l=l t ∧
        Q.raw.otherEndActualCutBilinear Q.selectedEnd D.c.x (D.c.v-D.c.w) (D.c.v-D.c.w)<1 := by
    filter_upwards [hMap.eventually hFar,hT] with t ht hD
    obtain ⟨_,_,_,_,hp,_,ho,hCl,hP,hM,hu⟩ := hD
    obtain ⟨D,hpD,hLD⟩ := hRoom (γ t) (((le_max_right a r).trans (le_max_left R _)).trans_lt ht) x₀ (l t) hp ho hCl hP hM
    refine ⟨((le_max_left A b).trans (le_max_right R _)).trans_lt ht,hu,D,hpD,hLD,hCo D ?_⟩
    rw [hpD]
    exact ((le_max_right A b).trans (le_max_right R _)).trans_lt ht
  have hγ₂ : ContDiffAt ℝ 2 γ 0 := hγ.of_le (by simp)
  refine ⟨γ,g,l,hx,hg,by simpa only [l,Function.comp_apply,hx] using hl,hγ,hCg,?_,?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr hTrue,hT,hγ₂.eventually (by decide)] with t ht hJ hc
    exact ⟨hJ.1,hc,hJ.2.2.2.1,ht⟩
  · have hF : Tendsto Prod.fst (𝓝 (B.c.x,B.c.l)) (𝓝 B.c.x) := continuous_fst.continuousAt.tendsto
    have hL : Tendsto Prod.snd (𝓝 (B.c.x,B.c.l)) (𝓝 B.c.l) := continuous_snd.continuousAt.tendsto
    filter_upwards [hF.eventually hFar,hF.eventually hRev,
      hL.eventually B.native_same_side_germ_is_automatic_in_a_label_neighborhood] with p hp hRead hLab
    intro D hd he
    have hPt : p.2.point=Q.selectedEnd.ι p.1 := by rw [←he,←hd]; exact D.c.marked
    have hG : D.c.l.germ=𝓝[B.A] (Q.selectedEnd.ι p.1) := by rw [he,hLab.2,hPt]
    have hDS := hCo D (hd.symm ▸ ((le_max_right A b).trans (le_max_right R _)).trans_lt hp)
    obtain ⟨hp',hg'⟩ := hRead D hd hG hDS
    exact ⟨hp',by change L (γ (g p.1))=p.2; rw [hp',hg',he]⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_remote_corner_has_one_intrinsic_bilateral_restart_chart
