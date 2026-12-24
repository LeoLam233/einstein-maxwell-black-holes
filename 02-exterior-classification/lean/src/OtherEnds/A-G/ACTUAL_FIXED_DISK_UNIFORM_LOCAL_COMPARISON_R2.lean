import TOD6_OTHER_END_ACTUAL_LOCAL_PROJECTED_COMPARISON_PAYS_DISK_SPEED_R3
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

/-- From two uniform pointwise local comparison prices, the pressure
can lose at most C*r before the entire radius-r disk is lifted in the
same original marked component. This pays both path-price assumptions
of the closed annular continuation simultaneously. -/
theorem other_end_actual_fixed_disk_from_same_uniform_local_comparison
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X) (hK : IsClosed K) (G : X → SpaceModel) (hGC : ContinuousOn G K)
    (hSame : ∀ l ∈ K, l.point = E.ι (G l))
    (π₀ : SpaceModel →L[ℝ] LabelPlane)
    (f : X → ℝ) (hf : ContinuousOn f K)
    (a C L r : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 < r)
    (x : X) (hx : x ∈ K) (hFar : E.R₀ < ‖G x‖-L*r)
    (hInit : a+C*r < f x) (W : Set LabelPlane) (lo hi : ℝ)
    (hLo : lo < ‖G x‖-L*r) (hHi : ‖G x‖+L*r < hi)
    (hCover : ∀ l ∈ K, a < f l → π₀ (G l) ∈ W)
    (hInj : ∀ q : {l : X // l ∈ K ∧ a < f l},
      ∃ U ∈ 𝓝 q, InjOn (fun z : {l : X // l ∈ K ∧ a < f l} => π₀ (G z.val)) U)
    (hRoom : ∀ y ∈ ball (π₀ (G x)) r,
      let P := fun t : ℝ => π₀ (G x)+t • (y-π₀ (G x))
      ∀ q ∈ K, a < f q → lo < ‖G q‖ → ‖G q‖ < hi →
        ∀ b ∈ Ico (0:ℝ) 1, π₀ (G q) = P b →
        ∃ c ∈ Ioc b 1, ∃ A : OtherEndActualPathPrefix (π₀ ∘ G) P q b c,
          MapsTo A.lift (Icc b c) {l | l ∈ K ∧ a < f l})
    (hLocal : ∀ q ∈ {l | l ∈ K ∧ a < f l}, ∃ U ∈ 𝓝 q,
      ∀ u v, u ∈ U ∩ {l | l ∈ K ∧ a < f l} → v ∈ U ∩ {l | l ∈ K ∧ a < f l} →
        dist (G u) (G v) ≤ L * dist (π₀ (G u)) (π₀ (G v)) ∧
        dist (f u) (f v) ≤ C * dist (π₀ (G u)) (π₀ (G v))) :
    ball (π₀ (G x)) r ⊆ W := by
  apply H.other_end_actual_native_fixed_disk_from_local_signed_rooms
    E K hK G hGC hSame π₀ f hf a (C*r) (L*r) r (mul_nonneg hC hr.le)
    (mul_nonneg hL hr.le) x hx hFar hInit W lo hi hLo hHi hCover hInj hRoom
  intro y hy P b _ F hF hMap hRead
  exact other_end_actual_local_projected_comparison_pays_both_disk_path_prices
    (π₀ ∘ G) G f {l | l ∈ K ∧ a < f l} L C hL hC hLocal
    (π₀ (G x)) y r hy b F hF hMap hRead

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_fixed_disk_from_same_uniform_local_comparison