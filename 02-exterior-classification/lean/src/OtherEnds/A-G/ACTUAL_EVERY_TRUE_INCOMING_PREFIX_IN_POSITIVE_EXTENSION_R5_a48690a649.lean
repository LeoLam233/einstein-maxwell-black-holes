import TOD6_OTHER_END_ACTUAL_A_MATCHED_OPEN_GERM_EXTENDS_THE_SAME_OUTWARD_MARKED_PREFIX_R3
import TOD6_OTHER_END_ACTUAL_ONE_BILATERAL_CHART_GIVES_A_UNIFORM_SAME_LABEL_SAME_SIGN_EXTENSION_GERM_R3
import TOD6_OTHER_END_ACTUAL_INTRINSIC_MARKED_UNIT_ARC_STAYS_IN_BOTH_FIXED_ORIGINAL_SHEETS
import TOD6_OTHER_END_ACTUAL_EVERY_ENTERING_UNIT_PREFIX_EQUALS_A_SHIFTED_SIGNED_BILATERAL_CHART_R2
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


/-- A single open marked window gives a uniform positive *time* of
continuation to every native outward prefix that ends there. The
incoming path chooses its own sign; no global smooth angle flow or
common orientation is supplied. -/
theorem other_end_actual_one_bilateral_marked_window_uniformly_extends_every_incoming_true_prefix
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x₀ : Q.raw.outside} {s A : ℝ}
    (B : OtherEndOriginalCornerSheetRoom Q x₀ s)
    (γ : ℝ→SpaceModel) (g : SpaceModel→ℝ) (L : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hg0 : g B.c.x=0) (hg : ContDiffAt ℝ ∞ g B.c.x)
    (hArc : ∀ᶠ t in 𝓝 0, OtherEndOriginalSmallMarkedArcAt Q x₀ s A γ L t)
    (hRev : ∀ᶠ p in 𝓝 (B.c.x,B.c.l), ∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s,
      D.c.x=p.1 → D.c.l=p.2 → γ (g p.1)=p.1 ∧ L (g p.1)=p.2) :
    ∃ V : Set (SpaceModel × OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
      IsOpen V ∧ (B.c.x,B.c.l)∈V ∧ ∃ δ>0,
      ∀ b>0, ∀ (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
        (c b,l b)∈V → 0≤deriv (fun z => ‖c z‖^2) 0 →
        (∀ t∈Icc 0 b, OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t) →
        ∃ m, OtherEndMarkedCornerPrefix Q x₀ s A (c 0) (l 0) (b+δ) m := by
  obtain ⟨V,hVo,hV,δ,hδ,hE⟩ := other_end_actual_one_bilateral_native_chart_smoothly_continues_all_incoming_unit_germs_for_uniform_time
    B γ g L hg0 hg hArc hRev
  refine ⟨V,hVo,hV,δ,hδ,?_⟩
  intro b hb c l hIn h0 hOld
  obtain ⟨k,m,hc,hl,hA⟩ := hE b hb c l hIn (hOld b ⟨hb.le,le_rfl⟩)
  exact ⟨m (b+δ),other_end_actual_matched_native_chart_splices_into_the_same_outward_prefix
    hb hδ c k l m h0 hOld hc hl hA⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_bilateral_marked_window_uniformly_extends_every_incoming_true_prefix
