import TOD6_OTHER_END_ACTUAL_ORIGINAL_MARKED_UNIT_ARC_CONDITION_PRESERVED_BY_GERMS_AND_SIGNED_CLOCKS_R2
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
theorem other_end_actual_one_bilateral_native_chart_smoothly_continues_all_incoming_unit_germs_for_uniform_time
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
        (c b,l b)∈V → OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l b →
        ∃ (k : ℝ→SpaceModel) (m : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
          c=ᶠ[𝓝 b]k ∧ l=ᶠ[𝓝 b]m ∧
            ∀ t∈Icc b (b+δ), OtherEndOriginalSmallMarkedArcAt Q x₀ s A k m t := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hArc
  let δ := r/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hNear : ∀ᶠ a in 𝓝 (0:ℝ), |a|<δ := by
    have hB : ∀ᶠ x in 𝓝 (0:ℝ), x∈Metric.ball (0:ℝ) δ := Metric.ball_mem_nhds 0 hδ
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hB
  have hFst : Tendsto (Prod.fst : SpaceModel × OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → SpaceModel)
      (𝓝 (B.c.x,B.c.l)) (𝓝 B.c.x) := continuous_fst.continuousAt.tendsto
  have hT : Tendsto (fun p : SpaceModel × OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) => g p.1)
      (𝓝 (B.c.x,B.c.l)) (𝓝 0) := by
    rw [←hg0]
    exact hg.continuousAt.tendsto.comp hFst
  have hg1 : ContDiffAt ℝ 1 g B.c.x := hg.of_le (by simp)
  let P := fun p : SpaceModel × OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) =>
    |g p.1|<δ ∧ ContDiffAt ℝ 1 g p.1 ∧ ∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s,
      D.c.x=p.1 → D.c.l=p.2 → γ (g p.1)=p.1 ∧ L (g p.1)=p.2
  have hP : ∀ᶠ p in 𝓝 (B.c.x,B.c.l), P p := by
    filter_upwards [hT.eventually hNear,hFst.eventually
      (hg1.eventually (by decide)),hRev] with p ha hG hR
    exact ⟨ha,hG,hR⟩
  obtain ⟨V,hSub,hVo,hV⟩ := _root_.mem_nhds_iff.mp hP
  refine ⟨V,hVo,hV,δ,hδ,?_⟩
  intro b _hb c l hIn ht
  let a := g (c b)
  have hHere := hSub hIn
  have ha : |a|<δ := hHere.1
  have hC : ∀ x : ℝ, |x|<r → OtherEndOriginalSmallMarkedArcAt Q x₀ s A γ L x := by
    intro x hx
    apply hBall
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx
  have hA := hC a (ha.trans (by dsimp [δ]; linarith))
  have hProd : ContinuousAt (fun z => (c z,l z)) b := ht.1.continuousAt.prodMk ht.2.1
  have hBack : ∀ᶠ z in 𝓝 b, γ (g (c z))=c z ∧ L (g (c z))=l z := by
    filter_upwards [hProd.tendsto.eventually (hVo.mem_nhds hIn),ht.2.2] with z hz hTrue
    obtain ⟨D,hx,hl,_⟩ := hTrue.2.2
    exact (hSub hz).2.2 D hx hl
  obtain ⟨σ,hσ,hS⟩ := other_end_actual_a_unit_curve_in_a_native_bilateral_clock_agrees_up_to_translation_and_sign
    (Q.raw.otherEndActualCutBilinear Q.selectedEnd) c γ g b (ht.1.of_le (by decide)) hHere.2.1
    (hA.1.of_le (by decide)) (hBack.mono (fun _ h => h.1))
    (ht.2.2.mono (fun _ h => h.2.1)) (hA.2.2.mono (fun _ h => h.2.1))
  let F := fun z => a+σ*(z-b)
  have hCc : c=ᶠ[𝓝 b]γ ∘ F := hS.mono fun _ h => h.2
  have hLl : l=ᶠ[𝓝 b]L ∘ F := by
    filter_upwards [hS,hBack] with z hZ hL
    exact hL.2.symm.trans (congrArg L hZ.1)
  have hAbs : |σ|=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  refine ⟨γ ∘ F,L ∘ F,hCc,hLl,?_⟩
  intro t ht'
  apply OtherEndOriginalSmallMarkedArcAt.signed_clock_shift γ L a b σ t hσ
  apply hC
  calc
    |a+σ*(t-b)| ≤ |a| + |σ| * |t-b| := by rw [←abs_mul]; exact abs_add_le _ _
    _ < δ+δ := by
      rw [hAbs,one_mul,abs_of_nonneg (sub_nonneg.mpr ht'.1)]
      exact add_lt_add_of_lt_of_le ha (by linarith [ht'.2])
    _ < r := by dsimp [δ]; linarith

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_bilateral_native_chart_smoothly_continues_all_incoming_unit_germs_for_uniform_time
