import TOD6_OTHER_END_ACTUAL_SPATIAL_AND_ORIGINAL_LABEL_LIMIT_R2
import TOD6_OTHER_END_ACTUAL_PREFIX_CLOSES_AT_SAME_LABEL_R3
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

/-- A lift with uniform spatial speed stops at one actual label in
the selected closed physical side, and its scalar interval prefix can
be closed without switching sheet or changing the original projection. -/
theorem other_end_actual_native_disk_prefix_closes_with_same_label
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (K : Set X) (hK : IsClosed K)
    (π : X → Y) (P : ℝ → Y) (hπ : ContinuousOn π K)
    (x : X) {r R a b L : ℝ} (hr : E.R₀ < r) (hab : a < b) (hL : 0 ≤ L)
    (F : ℝ → X) (G : ℝ → SpaceModel) (hF : ContinuousOn F (Ico a b))
    (h0 : F a = x) (hMem : MapsTo F (Ico a b) K)
    (hRead : ∀ t ∈ Ico a b, π (F t) = P t) (hP : ContinuousAt P b)
    (hSpeed : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, dist (G s) (G t) ≤ L*dist s t)
    (hSpatial : ∀ s ∈ Ioo a b, (F s).point = E.ι (G s))
    (hAnn : ∀ᶠ s in 𝓝[<] b, r ≤ ‖G s‖ ∧ ‖G s‖ ≤ R) :
    ∃ q ∈ K, ∃ A : OtherEndActualPathPrefix π P x a b, A.lift b = q ∧
      EqOn A.lift F (Ico a b) := by
  obtain ⟨u,q,_,_,_,hlim⟩ := H.other_end_actual_physical_path_stops_at_one_original_annulus_label
    E r R a b L hr hab hL F G (hF.mono Ioo_subset_Ico_self) hSpeed hSpatial hAnn
  have hDom : Ico a b ∈ 𝓝[<] b := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab),self_mem_nhdsWithin] with t ht htb
    exact ⟨ht.le,htb⟩
  have hDom' : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := hDom
  have hKmem : ∀ᶠ t in 𝓝[<] b, F t ∈ K := hDom'.mono hMem
  have hq : q ∈ K := hK.mem_of_tendsto hlim hKmem
  have hlimK : Tendsto F (𝓝[<] b) (𝓝[K] q) := by
    rw [nhdsWithin]
    exact le_inf hlim (le_principal_iff.mpr hKmem)
  have hπlim : Tendsto π (𝓝[K] q) (𝓝 (π q)) := hπ q hq
  have hReadLim : Tendsto P (𝓝[<] b) (𝓝 (π q)) :=
    (hπlim.comp hlimK).congr' (hDom'.mono hRead)
  have hEq : π q = P b := tendsto_nhds_unique hReadLim (hP.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨A,hA,hEqOn⟩ := other_end_actual_close_lift_prefix_at_one_sided_limit π P x q a b hab
    F h0 hF hRead hlim hEq
  exact ⟨q,hq,A,hA,hEqOn⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_disk_prefix_closes_with_same_label
