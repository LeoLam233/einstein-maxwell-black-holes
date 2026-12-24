import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_COMPLETION_HAUSDORFF_R9
import TOD6_OTHER_END_ACTUAL_NATIVE_DISK_CLOSE_FROM_LOCAL_SPEED_R2
import TOD6_OTHER_END_ACTUAL_FIXED_DISK_STRICT_LABEL_CONTINUATION_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- A fixed projected disk follows from original local inverse rooms.
The stopping-time objection is paid here by the original marked annulus
and by the strict inward-field reserve on the same physical labels. -/
theorem other_end_actual_native_fixed_disk_from_local_signed_rooms
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X) (hK : IsClosed K)
    (G : X → SpaceModel) (hGC : ContinuousOn G K)
    (hSame : ∀ l ∈ K, l.point = E.ι (G l))
    (π₀ : SpaceModel →L[ℝ] LabelPlane)
    (f : X → ℝ) (hf : ContinuousOn f K)
    (a C L r : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (x : X) (hx : x ∈ K) (hFar : E.R₀ < ‖G x‖-L)
    (hInit : a+C < f x) (W : Set LabelPlane) (lo hi : ℝ)
    (hLo : lo < ‖G x‖-L) (hHi : ‖G x‖+L < hi)
    (hCover : ∀ l ∈ K, a < f l → π₀ (G l) ∈ W)
    (hInj : ∀ q : {l : X // l ∈ K ∧ a < f l},
      ∃ U ∈ 𝓝 q, InjOn (fun z : {l : X // l ∈ K ∧ a < f l} => π₀ (G z.val)) U)
    (hRoom : ∀ y ∈ ball (π₀ (G x)) r,
      let P := fun t : ℝ => π₀ (G x)+t • (y-π₀ (G x))
      ∀ q ∈ K, a < f q → lo < ‖G q‖ → ‖G q‖ < hi →
        ∀ b ∈ Ico (0:ℝ) 1, π₀ (G q) = P b →
        ∃ c ∈ Ioc b 1, ∃ A : OtherEndActualPathPrefix (π₀ ∘ G) P q b c,
          MapsTo A.lift (Icc b c) {l | l ∈ K ∧ a < f l})
    (hPrice : ∀ y ∈ ball (π₀ (G x)) r,
      let P := fun t : ℝ => π₀ (G x)+t • (y-π₀ (G x))
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ F : ℝ → X,
        ContinuousOn F (Ico 0 b) → MapsTo F (Ico 0 b) {l | l ∈ K ∧ a < f l} →
        (∀ t ∈ Ico 0 b, π₀ (G (F t)) = P t) →
        (∀ t ∈ Ico 0 b, ∃ ε > 0, ∀ s ∈ Ico 0 b,
          |s-t| < ε → dist (G (F s)) (G (F t)) ≤ L*|s-t|) ∧
        (∀ t ∈ Ico 0 b, ∃ ε > 0, ∀ s ∈ Ico 0 b,
          |s-t| < ε → dist (f (F s)) (f (F t)) ≤ C*|s-t|)) :
    ball (π₀ (G x)) r ⊆ W := by
  let _ : T2Space M := H.hausdorff
  let _ : T2Space X := H.original_exterior_actual_separated_completion_is_Hausdorff
  let Z : Set X := {l | l ∈ K ∧ a < f l}
  let π : X → LabelPlane := π₀ ∘ G
  have hx' : a < f x := (le_add_of_nonneg_right hC).trans_lt hInit
  let z : Z := ⟨x,hx,hx'⟩
  have hπ : ContinuousOn π K := π₀.continuous.comp_continuousOn hGC
  apply other_end_actual_fixed_disk_from_strict_label_continuation π Z z r W hInj
  · intro y hy
    exact hRoom y hy x hx hx' (by linarith only [hLo,hL]) (by linarith only [hHi,hL])
      0 ⟨le_rfl,zero_lt_one⟩ (by simp)
  · intro y hy P b hb F hF₀ hF hMap hRead
    have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
    have hMapK : MapsTo F (Ico 0 b) K := fun t ht => (hMap ht).1
    obtain ⟨hSpeed,hPair⟩ := hPrice y hy b hb F hF hMap hRead
    have hMargin : a+C*b < f (F 0) := by
      change F 0 = x at hF₀
      rw [hF₀]
      have hCB : C*b ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hC
      linarith only [hCB,hInit]
    obtain ⟨_,_,A,_,hA,_⟩ := H.other_end_actual_native_disk_closes_from_local_inverse_speed
      E K hK π P hπ f hf x (G x) hFar hb.1 hb.2 hL hC F (G ∘ F) hF hF₀ hMapK hRead
      hP.continuousAt (hGC.comp hF hMapK) (congrArg G hF₀) hSpeed
      (fun t ht => hSame (F t) (hMapK (Ioo_subset_Ico_self ht))) hMargin
      (fun c hc _ t ht => by
        have htc : t ∈ Ico 0 b := ⟨ht.1,ht.2.trans_lt hc.2⟩
        obtain ⟨ε,hε,hE⟩ := hPair t htc
        exact ⟨ε,hε,fun s hs => hE s ⟨hs.1,hs.2.trans_lt hc.2⟩⟩)
    exact ⟨A,hA⟩
  · intro y hy P b hb A
    have hb' : b ∈ Ico (0:ℝ) 1 := ⟨hb.1.le,hb.2⟩
    let q := A.lift b
    let F : ℝ → X := fun t => (A.lift t).val
    have hb₀ : b ∈ Icc (0:ℝ) b := ⟨hb.1.le,le_rfl⟩
    have hMap : MapsTo F (Icc 0 b) K := fun t _ => (A.lift t).property.1
    have hCnt : ContinuousOn F (Icc 0 b) := continuous_subtype_val.comp_continuousOn A.cont
    have hContG : ContinuousOn (G ∘ F) (Icc 0 b) := hGC.comp hCnt hMap
    have hRead : ∀ t ∈ Ico 0 b, π₀ (G (F t)) = P t := fun t ht => A.read t (Ico_subset_Icc_self ht)
    obtain ⟨hSpeed,_⟩ := hPrice y hy b ⟨hb.1,hb.2.le⟩ F
      (hCnt.mono Ico_subset_Icc_self) (fun t _ => (A.lift t).property) hRead
    have hG0 : (G ∘ F) 0 = G x := congrArg (fun v : Z => G v.val) A.initial
    obtain ⟨_,hAnn⟩ := other_end_actual_open_disk_speed_and_annulus_from_local_inverse
      (G ∘ F) (G x) hb.2.le hL hG0 (hContG.mono Ico_subset_Icc_self) hSpeed
    have hWithin : 𝓝[<] b ≤ 𝓝[Icc (0:ℝ) b] b := by
      rw [nhdsWithin]
      apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb.1),self_mem_nhdsWithin] with t hT ht
      exact ⟨hT.le,ht.le⟩
    have hN : Tendsto (fun t => ‖(G ∘ F) t‖) (𝓝[<] b) (𝓝 ‖G q.val‖) :=
      ((hContG b hb₀).mono_left hWithin).norm
    have hAnnE : ∀ᶠ t in 𝓝[<] b, ‖(G ∘ F) t‖ ∈ Icc (‖G x‖-L) (‖G x‖+L) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb.1),self_mem_nhdsWithin] with t hT ht
      exact hAnn t ⟨hT.le,ht⟩
    have hEnd := isClosed_Icc.mem_of_tendsto hN hAnnE
    obtain ⟨c,hc,B,hB⟩ := hRoom y hy q.val q.property.1 q.property.2
      (hLo.trans_le hEnd.1) (hEnd.2.trans_lt hHi) b hb'
      (A.read b ⟨hb.1.le,le_rfl⟩)
    exact ⟨c,hc,B.lift,B.initial,B.cont,hB,B.read⟩
  · intro q
    exact hCover q.val q.property.1 q.property.2

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_fixed_disk_from_local_signed_rooms
