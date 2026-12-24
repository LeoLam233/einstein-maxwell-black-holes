import TOD6_HORIZON_ACTUAL_NORMALIZED_SHORT_WRITTEN_COMPARISON_R2
import TOD6_HORIZON_ACTUAL_UNIT_NULL_JOINT_SHORT_FLOW_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff NNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One chart realizes actual shifts of the original tail near its
limiting direction; the shifts are read in the little physical room
furnished by the genuine normalized equation. -/
theorem ClassificationInput.original_normalized_positive_tail_short_shift_from_chart
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (p : M) (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (q : GeodesicState) (V : Set GeodesicState) (hV : IsOpen V) (hq : q ∈ V)
    (hRoom : ∀ z ∈ V, z.1 ∈ (extChartAt STModel p).target)
    (K : ℝ≥0) (hLip : LipschitzOnWith K
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)) V)
    (hΓ : ContDiffAt ℝ ∞ (chartGamma (coordTensor H.g p)) q.1)
    (hA : ContDiffAt ℝ ∞ (H.originalAuxiliaryNullMetric O p) q.1)
    (hNear : ∀ᶠ x in 𝓝 q.1, DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O p) x)
    (hPos : 0 < H.originalAuxiliaryNullMetric O p q.1 q.2 q.2) :
    ∃ ρ > 0, ∃ τ > 0, ∃ f : GeodesicState × ℝ → GeodesicState,
      ContinuousOn f (ball q ρ ×ˢ Ioo (-τ) τ) ∧
      (∀ z ∈ ball q ρ, f (z,0) = z ∧ ∀ s ∈ Ioo (-τ) τ,
        (f (z,s)).1 ∈ (extChartAt STModel p).target ∧
        HasDerivAt (fun v => f (z,v))
          (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) (f (z,s))) s) ∧
      ∀ t ≥ τ, (c t).1 ∈ (extChartAt STModel p).source → phaseIn p (c t) ∈ ball q ρ →
        ∀ s ∈ Ioo (-τ) τ, (c (t+s)).1 ∈ (extChartAt STModel p).source ∧
          phaseIn p (c (t+s)) = f (phaseIn p (c t),s) := by
  obtain ⟨ρ,hρ,τ,hτ,f,hf,hFlow⟩ := horizon_unit_null_spray_actual_joint_short_flow
    (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) q hΓ hA hNear hPos V (hV.mem_nhds hq)
  refine ⟨ρ,hρ,τ,hτ,f,hf,?_,?_⟩
  · intro z hz
    refine ⟨(hFlow z hz).1,fun s hs => ⟨hRoom _ ((hFlow z hz).2 s hs).1,((hFlow z hz).2 s hs).2⟩⟩
  · intro t htTime ht htQ s hs
    let δ := max |s| (τ/2)
    have hδ : 0 < δ := (half_pos hτ).trans_le (le_max_right _ _)
    have hδ' : δ < τ := max_lt (abs_lt.mpr hs) (half_lt_self hτ)
    have hs' : s ∈ Icc (-δ) δ := abs_le.mp (le_max_left _ _)
    have h0 : (0:ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.mpr hδ.le,hδ.le⟩
    have hI : Icc (-δ) δ ⊆ Ioo (-τ) τ :=
      fun r hr => ⟨(neg_lt_neg hδ').trans_le hr.1,hr.2.trans_lt hδ'⟩
    let d := fun r => c (t+r)
    let q₀ := phaseIn p (c t)
    let w := fun r => f (q₀,r)
    have hd (r : ℝ) (hr : r ∈ Icc (-δ) δ) : H.OriginalNormalizedNullAt O d r := by
      have ht0 : 0 < t+r := by linarith only [htTime,hδ',hr.1]
      have hc := h (t+r) ht0
      have ha : HasDerivAt (fun z : ℝ => t+z) 1 r := (hasDerivAt_id r).const_add t
      refine ⟨hc.1.comp ha.continuousAt,?_⟩
      intro j hj
      have hJ := (hc.2 j hj).scomp r ha
      simpa only [d,one_smul,Function.comp_def] using hJ
    have hd0 : d 0 = phaseOut p (w 0) := by
      dsimp only [d,w]
      rw [add_zero,(hFlow q₀ htQ).1,phaseOut_in p ht]
    have hEq := H.original_normalized_short_written_comparison O p d w h0
      (Ioo (-τ) τ) isOpen_Ioo hI V hV hRoom K hLip hd (hFlow q₀ htQ).2 hd0 hs'
    have hW := hRoom (w s) ((hFlow q₀ htQ).2 s hs).1
    have hS : (c (t+s)).1 ∈ (extChartAt STModel p).source :=
      (congrArg Prod.fst hEq).symm ▸ (extChartAt STModel p).map_target hW
    exact ⟨hS,(congrArg (phaseIn p) hEq).trans (phaseIn_out p hW)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_normalized_positive_tail_short_shift_from_chart