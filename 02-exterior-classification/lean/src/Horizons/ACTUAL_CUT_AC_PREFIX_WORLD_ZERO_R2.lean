import TOD6_HORIZON_ACTUAL_CUT_CLOSURE_AC_NULL_TIP
import TOD6_HORIZON_ACTUAL_CUT_AC_TRUE_LOG_RADIAL

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ChartLipschitzCausalTrace.prefix
    {G : Cov2} {V : SpaceTimeModel → SpaceTimeModel} {z : SpaceTimeModel}
    {R a b d : ℝ} {c : ℝ → SpaceTimeModel}
    (h : ChartLipschitzCausalTrace G V z R c a b) (hd : d ≤ b) :
    ChartLipschitzCausalTrace G V z R c a d := by
  obtain ⟨K,hK⟩ := h.lipschitz
  obtain ⟨r,hr,hR⟩ := h.buffer
  have hSub : Icc a d ⊆ Icc a b := Icc_subset_Icc le_rfl hd
  exact ⟨⟨K,hK.mono hSub⟩,⟨r,hr,fun _ hT => hR (hSub hT)⟩,
    h.jet.mono fun _ hJ hs => hJ ⟨hs.1,hs.2.trans_le hd⟩⟩

/-- For the same actual rough trace, each nontrivial prefix is
future null. Differentiating the null world relation only where
the physical path has a derivative recovers its exact radial jet. -/
theorem ClassificationInput.actual_cut_AC_trace_prefix_radial_ae
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (c : ℝ → SpaceTimeModel) {a b : ℝ} (hab : a ≤ b)
    (hC : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r c a b)
    (hCut : ∀ t ∈ Icc a b, (extChartAt STModel p).symm (c t) ∈ closure (range H.cut.inclusion))
    (hDist : ∀ t ∈ Ioo a b, c a ≠ c t) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b →
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => B.log (c a) (c s)) (d • B.log (c a) (c t)) t := by
  have hInitial : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hFacts (t : ℝ) (ht : t ∈ Ioo a b) :=
    H.original_cut_closure_lipschitz_trace_has_future_null_normal_tip p ho B C c ht.1.le
      (hC.prefix ht.2.le) (hDist t ht) (hCut a hInitial) (hCut t (Ioo_subset_Icc_self ht))
  filter_upwards [hC.jet] with t hJ ht
  obtain ⟨w,hw,hW⟩ := hJ ht
  have h0 : (fun s => B.world (c a) (c s)) =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
    (show ∀ᶠ u in 𝓝 t, u ∈ Ioo a b from isOpen_Ioo.mem_nhds ht).mono fun s hs => (hFacts s hs).1
  exact H.actual_cut_lipschitz_trace_log_radial_derivative p ho B C (hC.maps hInitial)
    (hC.maps (Ioo_subset_Icc_self ht)) hw h0 (hFacts t ht).2.1 (hFacts t ht).2.2 hW

end
end EMClassification
#print axioms EMClassification.ChartLipschitzCausalTrace.prefix
#print axioms EMClassification.ClassificationInput.actual_cut_AC_trace_prefix_radial_ae
