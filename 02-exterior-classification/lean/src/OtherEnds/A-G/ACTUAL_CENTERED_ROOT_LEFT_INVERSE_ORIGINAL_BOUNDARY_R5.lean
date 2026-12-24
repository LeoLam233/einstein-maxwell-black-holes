import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_OWN_CUT_BOUNDARY_WEAK_SIGN_READ_R2
import TOD6_OTHER_END_ACTUAL_PROJECTED_ROOT_RECOVERS_SAME_LABEL_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The centered maximum-root section is the actual inverse of projection
on a neighborhood within the same original cut-component boundary.
This is a genuine left-inverse on labels and not just on basepoints. -/
theorem OtherEndActualSignedCutRoom.actual_centered_root_left_inverse_on_original_boundary
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x : SpaceModel}
    {l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)}
    (D : OtherEndActualSignedCutRoom Q x l)
    (x₀ : Q.raw.outside)
    (K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)))
    (hl : l ∈ K)
    (G : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → SpaceModel)
    (hG : ContinuousOn G K) (hX : G l = x)
    (hMark : ∀ q ∈ K, Q.selectedEnd.R₀ < ‖G q‖ ∧ q.point = Q.selectedEnd.ι (G q) ∧
      q.point ∉ Q.raw.outside ∧ q ∈ closure
        {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point})
    (B : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (π : SpaceModel →L[ℝ] LabelPlane)
    (hπ : ∀ u, π (B u) = u.1)
    (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) (s t : LabelPlane → ℝ)
    (L : LabelPlane → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hRoom : ∀ y ∈ ball 0 δ, s y ∈ Ioo (-τ) τ ∧ D.f (x+B (y,s y)) = 0 ∧
      t y ∈ Ioo (-τ) τ ∧ D.g (x+B (y,t y)) = 0 ∧
      StrictMonoOn (fun z => D.f (x+B (y,z))) (Ioo (-τ) τ) ∧
      StrictMonoOn (fun z => D.g (x+B (y,z))) (Ioo (-τ) τ))
    (hL : ∀ y ∈ ball 0 δ,
      (L y).point = Q.selectedEnd.ι (x+B (y,max (s y) (t y))) ∧
      (L y).germ = 𝓝[D.A] (L y).point)
    (hSide : ∀ y ∈ ball 0 δ, ∀ u ∈ Ioo (-τ) τ,
      Q.selectedEnd.ι (x+B (y,u)) ∈ D.A ↔ 0 < D.f (x+B (y,u)) ∧ 0 < D.g (x+B (y,u))) :
    ∃ U ∈ 𝓝 l, ∀ q ∈ U ∩ K, π (G q)-π x ∈ ball 0 δ ∧ L (π (G q)-π x) = q := by
  let Y := ball (0:LabelPlane) δ ×ˢ Ioo (-τ) τ
  let J (y : SpaceModel) := B.symm (y-x)
  have hJ0 : J x = 0 := by simp [J]
  have hCont : Continuous J := B.symm.continuous.comp (continuous_id.sub continuous_const)
  have hYo : IsOpen Y := isOpen_ball.prod isOpen_Ioo
  have hY0 : (0:LabelPlane × ℝ) ∈ Y := ⟨mem_ball_self hδ,neg_lt_zero.mpr hτ,hτ⟩
  have hNx : J ⁻¹' Y ∈ 𝓝 x := hCont.continuousAt (hJ0.symm ▸ hYo.mem_nhds hY0)
  have hInt : ∀ v, x+B (J v) = v := by
    intro v
    rw [show B (J v) = v-x from B.apply_symm_apply (v-x)]
    abel
  have hCF : ContDiffAt ℝ 1 D.f x := D.f_smooth.of_le (by simp)
  have hCG : ContDiffAt ℝ 1 D.g x := D.g_smooth.of_le (by simp)
  have hNf : ∀ᶠ v in 𝓝 x, ContinuousAt D.f v :=
    (hCF.eventually (by decide)).mono fun _ hv => hv.continuousAt
  have hNg : ∀ᶠ v in 𝓝 x, ContinuousAt D.g v :=
    (hCG.eventually (by decide)).mono fun _ hv => hv.continuousAt
  have hGx : Tendsto G (𝓝[K] l) (𝓝 x) := by rw [←hX]; exact hG l hl
  have hLo : IsOpen (OriginalExteriorSideGerm.sideWindow
      (sheets:=originalExteriorSideLabels Q.raw.outside) D.W D.A) :=
    OriginalExteriorSideGerm.isOpen_side_window D.W D.A D.W_open D.A_open
  have hLs : l ∈ OriginalExteriorSideGerm.sideWindow D.W D.A := by
    refine ⟨D.here,?_⟩
    change D.A ∈ l.germ
    rw [D.germ]
    exact self_mem_nhdsWithin
  have hEvent : ∀ᶠ q in 𝓝[K] l,
      q ∈ OriginalExteriorSideGerm.sideWindow D.W D.A ∧
      J (G q) ∈ Y ∧ ContinuousAt D.f (G q) ∧ ContinuousAt D.g (G q) := by
    filter_upwards [nhdsWithin_le_nhds (hLo.mem_nhds hLs),hGx.eventually hNx,
      hGx.eventually hNf,hGx.eventually hNg] with q h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨U,hU,hEv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEvent
  refine ⟨U,hU,?_⟩
  intro q hq
  obtain ⟨hqW,hY,hf,hg⟩ := hEv hq
  obtain ⟨hR,hQ,hOut,hCls⟩ := hMark q hq.2
  let y := (J (G q)).1
  let z := (J (G q)).2
  have hV : G q = x+B (y,z) := (hInt (G q)).symm
  have hy : y ∈ ball 0 δ := hY.1
  have hz : z ∈ Ioo (-τ) τ := hY.2
  have hSign : ∀ᶠ u in 𝓝 (G q), Q.selectedEnd.ι u ∈ D.A ↔ 0 < D.f u ∧ 0 < D.g u := by
    have hN : ∀ᶠ u in 𝓝 (G q), J u ∈ Y := hCont.continuousAt (hYo.mem_nhds hY)
    filter_upwards [hN] with u hu
    have h := hSide (J u).1 hu.1 (J u).2 hu.2
    simpa only [Prod.mk.eta,hInt] using h
  have hWeak := Q.raw.other_end_actual_own_cut_component_boundary_reads_two_written_weak_signs
    Q.selectedEnd x₀ q (G q) hR hQ hOut hCls D.W D.A D.W_open D.A_open D.A_inside hqW D.f D.g hf hg hSign
  have hLabel := (D.detect q hqW).2
  refine ⟨?_,other_end_actual_projected_root_section_recovers_same_original_label
    Q.selectedEnd.ι D.A x B π hπ (ball 0 δ) (Ioo (-τ) τ) s t D.f D.g
    hRoom L hL q (G q) hQ hLabel y z hy hz hV hWeak⟩
  have he : π (G q)-π x = y := by rw [hV,map_add,hπ]; abel
  rwa [he]

end
end EMClassification
#print axioms EMClassification.OtherEndActualSignedCutRoom.actual_centered_root_left_inverse_on_original_boundary
