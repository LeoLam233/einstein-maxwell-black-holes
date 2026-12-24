import TOD6_OTHER_END_ACTUAL_TWO_LEG_WRITTEN_SAME_PATCH
import TOD6_OTHER_END_ACTUAL_VARIATION_RETAINS_CLOSED_PATCH_R2
import TOD6_OTHER_END_ACTUAL_VARIATION_RETAINS_PATCH_FAMILY_R2
import TOD6_OTHER_END_ACTUAL_SCREEN_ARRIVAL_KEEPS_PATCH
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- Two actual second-jet trials with the same middle curve give
one marked-patch visit which survives later legs. The physical
height may place the varied joint on either side. -/
theorem other_end_two_actual_screen_trials_retain_marked_crossing
    (A P : Set (actualPathClassCover o))
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (hLN : L.world = 0) (hRN : R.world = 0)
    {X Y Z Xₐ X_q X_b : SpaceTimeModel} {u v : ℝ → SpaceTimeModel}
    {a₀ q₀ b₀ : ℝ → actualPathClassCover o}
    (hL : L.Trial X Y u) (hR : R.Trial Y Z v)
    (ha : H.CoverJet2 o a X Xₐ a₀) (hq : H.CoverJet2 o q Y X_q q₀)
    (hb : H.CoverJet2 o b Z X_b b₀)
    (hLI : H.g (H.coverPoint o q) L.k1 X_q < H.g (H.coverPoint o a) L.k0 Xₐ + L.gain u)
    (hRI : H.g (H.coverPoint o b) R.k1 X_b < H.g (H.coverPoint o q) R.k0 X_q + R.gain v)
    (hIn : otherEndScreenIncoming (H:=H) A a₀)
    (O U : Set SpaceTimeModel) (hO : IsOpen O) (hU : IsOpen U)
    (height : actualPathClassCover o → ℝ) (hHeight : Continuous height)
    (l r : ℝ) (hl : 0 < l) (hl' : l < 1) (hr : 0 < r) (hr' : r < 1)
    (hNearL : ∀ t ∈ Icc l 1, L.path t ∈ O ∩ L.D.O)
    (hNearR : ∀ t ∈ Icc 0 r, R.path t ∈ U ∩ R.D.O)
    (hS₀ : height (L.D.lift (L.path l)) < 0) (hS₁ : 0 < height (R.D.lift (R.path r)))
    (hPL : ∀ z ∈ O, height (L.D.lift z) = 0 → L.D.lift z ∈ P)
    (hPR : ∀ z ∈ U, height (R.D.lift z) = 0 → R.D.lift z ∈ P) :
    otherEndScreenThrough (H:=H) A P b₀ := by
  obtain ⟨_,f,g,hf,hfEnds,hfg,hfT⟩ :=
    hL.other_end_shortcut_retains_true_written_family hLN ha hq hLI
  obtain ⟨_,F,G,hF,hFEnds,hFG,hFT⟩ :=
    hR.other_end_shortcut_retains_true_written_family hRN hq hb hRI
  obtain ⟨hWinL,hFixL⟩ := other_end_actual_variation_retains_closed_patch_and_fixed_positions
    _ _ _ _ _ hf O hO l 1 hl.le le_rfl hl'.le (fun t ht => (hNearL t ht).1)
  obtain ⟨hWinR,hFixR⟩ := other_end_actual_variation_retains_closed_patch_and_fixed_positions
    _ _ _ _ _ hF U hU 0 r le_rfl hr'.le hr.le (fun t ht => (hNearR t ht).1)
  have hHL : ContinuousAt (height ∘ L.D.lift) (L.path l) :=
    hHeight.continuousAt.comp
      (L.D.cont.continuousAt (L.D.openO.mem_nhds (hNearL l ⟨le_rfl,hl'.le⟩).2))
  have hHR : ContinuousAt (height ∘ R.D.lift) (R.path r) :=
    hHeight.continuousAt.comp
      (R.D.cont.continuousAt (R.D.openO.mem_nhds (hNearR r ⟨hr.le,le_rfl⟩).2))
  have hNeg := (hHL.tendsto.comp (hFixL l ⟨hl.le,hl'.le⟩)).eventually (Iio_mem_nhds hS₀)
  have hPos := (hHR.tendsto.comp (hFixR r ⟨hr.le,hr'.le⟩)).eventually (Ioi_mem_nhds hS₁)
  have hSa : ∀ᶠ e in 𝓝[>] (0:ℝ), a₀ e ∈ L.D.site :=
    ha.cont.continuousWithinAt.eventually (L.D.openSite.eventually_mem (ha.val.symm ▸ L.src))
  have hSql : ∀ᶠ e in 𝓝[>] (0:ℝ), q₀ e ∈ L.D.site :=
    hq.cont.continuousWithinAt.eventually (L.D.openSite.eventually_mem (hq.val.symm ▸ L.dst))
  have hSqr : ∀ᶠ e in 𝓝[>] (0:ℝ), q₀ e ∈ R.D.site :=
    hq.cont.continuousWithinAt.eventually (R.D.openSite.eventually_mem (hq.val.symm ▸ R.src))
  have hSb : ∀ᶠ e in 𝓝[>] (0:ℝ), b₀ e ∈ R.D.site :=
    hb.cont.continuousWithinAt.eventually (R.D.openSite.eventually_mem (hb.val.symm ▸ R.dst))
  unfold otherEndScreenThrough
  filter_upwards [hIn,hfT,hFT,hWinL,hWinR,hNeg,hPos,hSa,hSql,hSqr,hSb]
    with e heIn hef heF heOL heOR heNeg hePos hea heqL heqR heb
  have ha' : L.D.lift (f e 0) = a₀ e := by rw [(hfEnds e).1]; exact L.D.back _ hea
  have hqL : L.D.lift (f e 1) = q₀ e := by rw [(hfEnds e).2]; exact L.D.back _ heqL
  have hqR : R.D.lift (F e 0) = q₀ e := by rw [(hFEnds e).1]; exact R.D.back _ heqR
  have hb' : R.D.lift (F e 1) = b₀ e := by rw [(hFEnds e).2]; exact R.D.back _ heb
  obtain ⟨z,hz,haz,hzb⟩ := other_end_two_actual_shortened_arcs_visit_same_physical_patch
    L R (f e) (g e) (F e) (G e) hef heF (hfg e) (hFG e) (hqL.trans hqR.symm)
    P height hHeight l r hl hl' hr hr' heNeg hePos
    (fun t ht => hPL _ (heOL t ht)) (fun t ht => hPR _ (heOR t ht))
  rw [ha'] at haz
  rw [hb'] at hzb
  obtain ⟨k,hk,heq|hki⟩ := heIn
  · exact ⟨k,hk,z,hz,heq.symm ▸ haz,hzb⟩
  · exact ⟨k,hk,z,hz,Relation.TransGen.trans hki haz,hzb⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_two_actual_screen_trials_retain_marked_crossing