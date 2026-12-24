import TOD6_OTHER_END_ACTUAL_NATIVE_DISK_PREFIX_CLOSES_SAME_LABEL_RESERVE_R4
import TOD6_OTHER_END_ACTUAL_OPEN_DISK_SPEED_FROM_LOCAL_INVERSE
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace Y] [T2Space Y]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- An actual projected radius reaches the same original label at
its finite endpoint with a strict signed reserve. This closes the
radius in the physical label space, not just its Cartesian image. -/
theorem other_end_actual_native_disk_closes_from_local_inverse_speed
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X) (hK : IsClosed K)
    (π : X → Y) (P : ℝ → Y) (hπ : ContinuousOn π K)
    (f : X → ℝ) (hf : ContinuousOn f K)
    (x : X) (u : SpaceModel) {b L a C : ℝ} (hr : E.R₀ < ‖u‖-L) (hb : 0 < b) (hb₁ : b ≤ 1) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (F : ℝ → X) (G : ℝ → SpaceModel) (hF : ContinuousOn F (Ico 0 b))
    (h0 : F 0 = x) (hMem : MapsTo F (Ico 0 b) K)
    (hRead : ∀ t ∈ Ico 0 b, π (F t) = P t) (hP : ContinuousAt P b)
    (hG : ContinuousOn G (Ico 0 b)) (hG0 : G 0 = u)
    (hSpeed : ∀ t ∈ Ico 0 b, ∃ ε > 0, ∀ s ∈ Ico 0 b,
      |s-t| < ε → dist (G s) (G t) ≤ L*|s-t|)
    (hSpatial : ∀ s ∈ Ioo 0 b, (F s).point = E.ι (G s))
    (hStart : a+C*b < f (F 0))
    (hLocal : ∀ c ∈ Ico 0 b, (∀ t ∈ Icc 0 c, a ≤ f (F t)) →
      ∀ t ∈ Icc 0 c, ∃ ε > 0, ∀ s ∈ Icc 0 c,
        |s-t| < ε → dist (f (F s)) (f (F t)) ≤ C*|s-t|) :
    ∃ q ∈ K, ∃ A : OtherEndActualPathPrefix π P x 0 b,
      A.lift b = q ∧ MapsTo A.lift (Icc 0 b) {l | l ∈ K ∧ a < f l} ∧ EqOn A.lift F (Ico 0 b) := by
  obtain ⟨hGlobal,hAnn⟩ := other_end_actual_open_disk_speed_and_annulus_from_local_inverse
    G u hb₁ hL hG0 hG hSpeed
  have hT : ∀ᶠ t in 𝓝[<] b, t ∈ Ico (0:ℝ) b := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb),self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht.le,ht'⟩
  exact H.other_end_actual_native_disk_prefix_closes_wholly_in_strict_label
    E K hK π P hπ f hf x hr hb hL hC F G hF h0 hMem hRead hP
    (fun s hs t ht => hGlobal s (Ioo_subset_Ico_self hs) t (Ioo_subset_Ico_self ht))
    hSpatial (hT.mono hAnn) hStart hLocal

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_disk_closes_from_local_inverse_speed