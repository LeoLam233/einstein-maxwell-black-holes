import TOD6_OTHER_END_ACTUAL_NATIVE_DISK_PREFIX_ONE_LABEL_CLOSURE_R2
import TOD6_OTHER_END_ACTUAL_OPEN_PREFIX_QUANTITATIVE_PAIRING_RESERVE_R4
import TOD6_OTHER_END_ACTUAL_SAME_LIMIT_LABEL_STRICT_PAIRING_RESERVE_R4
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
theorem other_end_actual_native_disk_prefix_closes_wholly_in_strict_label
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X) (hK : IsClosed K)
    (π : X → Y) (P : ℝ → Y) (hπ : ContinuousOn π K)
    (f : X → ℝ) (hf : ContinuousOn f K)
    (x : X) {r R b L a C : ℝ} (hr : E.R₀ < r) (hb : 0 < b) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (F : ℝ → X) (G : ℝ → SpaceModel) (hF : ContinuousOn F (Ico 0 b))
    (h0 : F 0 = x) (hMem : MapsTo F (Ico 0 b) K)
    (hRead : ∀ t ∈ Ico 0 b, π (F t) = P t) (hP : ContinuousAt P b)
    (hSpeed : ∀ s ∈ Ioo 0 b, ∀ t ∈ Ioo 0 b, dist (G s) (G t) ≤ L*dist s t)
    (hSpatial : ∀ s ∈ Ioo 0 b, (F s).point = E.ι (G s))
    (hAnn : ∀ᶠ s in 𝓝[<] b, r ≤ ‖G s‖ ∧ ‖G s‖ ≤ R)
    (hStart : a+C*b < f (F 0))
    (hLocal : ∀ c ∈ Ico 0 b, (∀ t ∈ Icc 0 c, a ≤ f (F t)) →
      ∀ t ∈ Icc 0 c, ∃ ε > 0, ∀ s ∈ Icc 0 c,
        |s-t| < ε → dist (f (F s)) (f (F t)) ≤ C*|s-t|) :
    ∃ q ∈ K, ∃ A : OtherEndActualPathPrefix π P x 0 b,
      A.lift b = q ∧ MapsTo A.lift (Icc 0 b) {l | l ∈ K ∧ a < f l} ∧ EqOn A.lift F (Ico 0 b) := by
  obtain ⟨q,hq,A,hAt,hEq⟩ := H.other_end_actual_native_disk_prefix_closes_with_same_label
    E K hK π P hπ x hr hb hL F G hF h0 hMem hRead hP hSpeed hSpatial hAnn
  have hDom : ∀ᶠ t in 𝓝[<] b, t ∈ Ico (0:ℝ) b := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hb),self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht.le,ht'⟩
  have hB : b ∈ Icc (0:ℝ) b := ⟨hb.le,le_rfl⟩
  have hLim : Tendsto F (𝓝[<] b) (𝓝 q) := by
    have hSub : 𝓝[<] b ≤ 𝓝[Icc (0:ℝ) b] b := by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hDom.mono (fun _ ht => Ico_subset_Icc_self ht)))
    have hA' := (A.cont b hB).mono_left hSub
    rw [hAt] at hA'
    exact hA'.congr' (hDom.mono hEq)
  have hLim' : Tendsto F (𝓝[<] b) (𝓝[K] q) := by
    rw [nhdsWithin]
    exact le_inf hLim (le_principal_iff.mpr (hDom.mono hMem))
  have hRes := other_end_actual_open_prefix_keeps_quantitative_pairing_reserve
    (f ∘ F) b a C hC (hf.comp hF hMem) hStart hLocal
  have hGood := other_end_actual_same_limit_label_strict_pairing_reserve
    (f ∘ F) b a C (f q) hb hStart hRes ((show Tendsto f (𝓝[K] q) (𝓝 (f q)) from hf q hq).comp hLim')
  refine ⟨q,hq,A,hAt,?_,hEq⟩
  intro t ht
  change A.lift t ∈ K ∧ a < f (A.lift t)
  rcases lt_or_eq_of_le ht.2 with hLt | hEqEnd
  · have hI : t ∈ Ico (0:ℝ) b := ⟨ht.1,hLt⟩
    rw [hEq hI]
    refine ⟨hMem hI,?_⟩
    change a < (f ∘ F) t
    exact (lt_sub_iff_add_lt.mpr hStart).trans_le (hRes t hI)
  · subst t
    rw [hAt]
    exact ⟨hq,hGood⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_disk_prefix_closes_wholly_in_strict_label