import TOD6_HORIZON_ACTUAL_CUT_AC_PREFIX_WORLD_ZERO_R2
import TOD6_HORIZON_ACTUAL_WRITTEN_LOG_COMPACT_LIPSCHITZ
import TOD6_HORIZON_ACTUAL_AC_RADIAL_DIRECTIONS_MATCH
import TOD6_HORIZON_ACTUAL_AC_LOG_FIXED_RAY_ENDPOINT

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An actual Lipschitz causal trace trapped in the achronal
original cut closure stays on one physical affinely launched
geodesic ray locally. The proof neither assumes the trace is
smooth nor replaces its physical normal logarithm. -/
theorem ClassificationInput.actual_cut_AC_trace_same_affine_ray
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor H.g p) O z}
    (B : ActualNormalBox A)
    (C : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p))
    (c : ℝ → SpaceTimeModel) {a b d e s : ℝ} (hab : a ≤ b)
    (hC : ChartLipschitzCausalTrace (coordTensor H.g p) (writtenTime H.timeDirection p) z B.r c a b)
    (hCut : ∀ t ∈ Icc a b, (extChartAt STModel p).symm (c t) ∈ closure (range H.cut.inclusion))
    (hDist : ∀ t ∈ Ioo a b, c a ≠ c t)
    (hd : a < d) (he : e < b) (hs : s ∈ Ioo d e) :
    let v := B.log (c a) (c s)
    B.world (c a) (c s) = 0 ∧
    ∃ ρ : ℝ → ℝ, ρ s = 1 ∧ ∀ t ∈ Ioo d e, 0 < ρ t ∧
      B.log (c a) (c t) = ρ t • v ∧ c t = A.endpoint (c a) (ρ t • v) := by
  dsimp only
  let L : SpaceTimeModel →L[ℝ] ℝ := -(chartB (coordTensor H.g p) (c a)
    (writtenTime H.timeDirection p (c a)))
  let u := fun t => B.log (c a) (c t)
  have hA : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hx := hC.maps hA
  have hDS : d ≤ e := hs.1.le.trans hs.2.le
  have hSub : Icc d e ⊆ Ioo a b := fun _ ht => ⟨hd.trans_le ht.1,ht.2.trans_lt he⟩
  have hPos (t : ℝ) (ht : t ∈ Icc d e) : 0 < L (u t) := by
    have hAt := hSub ht
    have h := B.ac_trace_log_causal C hC (Ioo_subset_Icc_self hAt) (hDist t hAt)
    change 0 < -chartB (coordTensor H.g p) (c a) (writtenTime H.timeDirection p (c a)) (u t)
    rw [chartB_symm H.g H.lorentz p (c a)]
    exact neg_pos.mpr h.2
  obtain ⟨r,hr,hrC⟩ := hC.buffer
  obtain ⟨K,hK⟩ := hC.lipschitz
  obtain ⟨N,hN⟩ := B.log_terminal_lipschitz_closed_ball hx hr
  have hL : LipschitzOnWith (N*K) u (Icc d e) :=
    (hN.comp hK hrC).mono (fun _ ht => Ioo_subset_Icc_self (hSub ht))
  have hR₀ := H.actual_cut_AC_trace_prefix_radial_ae p ho B C c hab hC hCut hDist
  have hR : ∀ᵐ t ∂volume, t ∈ Ioo d e →
      ∃ k : ℝ, 0 < k ∧ HasDerivAt u (k • u t) t :=
    hR₀.mono fun _ hJ ht => hJ (hSub (Ioo_subset_Icc_self ht))
  obtain ⟨q,hq,hMin⟩ := (isCompact_Icc (a:=d) (b:=e)).exists_isMinOn
    ⟨d,le_rfl,hDS⟩ (L.continuous.comp_continuousOn hL.continuousOn)
  obtain ⟨w,hw,hMax⟩ := (isCompact_Icc (a:=d) (b:=e)).exists_isMaxOn
    ⟨d,le_rfl,hDS⟩ hL.continuousOn.norm
  have hSame (t : ℝ) (ht : t ∈ Ioo d e) : (L (u t))⁻¹ • u t = (L (u s))⁻¹ • u s := by
    rcases le_total s t with hst|hts
    · exact horizon_AC_radial_directions_match u L _ hL _ _ (hPos q hq) (norm_nonneg _)
         (fun _ hJ => hMin hJ) (fun _ hJ => hMax hJ) hR hs ht hst
    · exact (horizon_AC_radial_directions_match u L _ hL _ _ (hPos q hq) (norm_nonneg _)
         (fun _ hJ => hMin hJ) (fun _ hJ => hMax hJ) hR ht hs hts).symm
  have hi := hSub (Ioo_subset_Icc_self hs)
  refine ⟨(H.original_cut_closure_lipschitz_trace_has_future_null_normal_tip p ho B C c hi.1.le
    (hC.prefix hi.2.le) (hDist s hi) (hCut a hA) (hCut s (Ioo_subset_Icc_self hi))).1,?_⟩
  exact B.fixed_ray_from_normalized_log (c a) hx c (Ioo d e)
    (fun _ ht => hC.maps (Ioo_subset_Icc_self (hSub (Ioo_subset_Icc_self ht))))
    L hs (fun _ ht => hPos _ (Ioo_subset_Icc_self ht)) hSame

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_cut_AC_trace_same_affine_ray
