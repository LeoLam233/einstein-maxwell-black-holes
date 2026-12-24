import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
import TOD6_HORIZON_ACTUAL_NORMALIZED_POSITIVE_TAIL_SHORT_SHIFT_R2
import TOD6_HORIZON_ACTUAL_COFINAL_SHIFT_GERM_ALGEBRA_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff NNReal
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The real local normalized null equation generates the matching
shift germs of the same original physical trajectory. -/
theorem ClassificationInput.original_horizon_actual_positive_short_shift_germs
    (H : ClassificationInput (M:=M) (S:=S))
    (O : (x : M) → TVec x) (c : ℝ → M × SpaceTimeModel)
    (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (p : M) (y : OriginalHorizonPhase M) (hp : y.raw.1 ∈ (extChartAt STModel p).source)
    (V : Set GeodesicState) (hV : IsOpen V) (hq : phaseIn p y.raw ∈ V)
    (hRoom : ∀ z ∈ V, z.1 ∈ (extChartAt STModel p).target)
    (K : ℝ≥0) (hLip : LipschitzOnWith K
      (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)) V)
    (hΓ : ContDiffAt ℝ ∞ (chartGamma (coordTensor H.g p)) (phaseIn p y.raw).1)
    (hA : ContDiffAt ℝ ∞ (H.originalAuxiliaryNullMetric O p) (phaseIn p y.raw).1)
    (hNear : ∀ᶠ x in 𝓝 ((phaseIn p y.raw).1), DifferentiableAt ℝ (H.originalAuxiliaryNullMetric O p) x)
    (hPos : 0 < H.originalAuxiliaryNullMetric O p (phaseIn p y.raw).1 (phaseIn p y.raw).2 (phaseIn p y.raw).2) :
    ∃ (U : Set (OriginalHorizonPhase M)) (τ : ℝ) (F : GeodesicState × ℝ → GeodesicState),
      IsOpen U ∧ y ∈ U ∧ 0 < τ ∧
      ∀ w ∈ U, ∀ s ∈ Ioo (-τ) τ,
        (F (phaseIn p w.raw,s)).1 ∈ (extChartAt STModel p).target ∧
        HasDerivAt (fun v => F (phaseIn p w.raw,v))
          (horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
            (F (phaseIn p w.raw,s))) s ∧
        HorizonActualCofinalShift (fun t => ⟨c t⟩) s w
          ⟨phaseOut p (F (phaseIn p w.raw,s))⟩ := by
  let q := phaseIn p y.raw
  obtain ⟨ρ,hρ,τ,hτ,F,hF,hLocal,hShift⟩ :=
    H.original_normalized_positive_tail_short_shift_from_chart O p c h q V hV hq hRoom K hLip hΓ hA hNear hPos
  let U := {w : OriginalHorizonPhase M | w.raw.1 ∈ (extChartAt STModel p).source ∧
    phaseIn p w.raw ∈ ball q ρ}
  have hU : IsOpen U := H.original_horizon_phase_chart_read_open p _ isOpen_ball
  refine ⟨U,τ,F,hU,⟨hp,mem_ball_self hρ⟩,hτ,?_⟩
  intro w hw s hs'
  have hJet := ((hLocal _ hw.2).2 s hs')
  refine ⟨hJet.1,hJet.2,?_⟩
  let P := fun z : OriginalHorizonPhase M => (⟨phaseOut p (F (phaseIn p z.raw,s))⟩ : OriginalHorizonPhase M)
  have hP : ContinuousOn P U := by
    intro z hz
    have hR := H.original_horizon_phase_chart_read_continuousAt p z hz.1
    have hY : ContinuousAt (fun w : OriginalHorizonPhase M => (phaseIn p w.raw,s)) z :=
      hR.prodMk continuousAt_const
    have hFc : ContinuousAt F (phaseIn p z.raw,s) :=
      hF.continuousAt (prod_mem_nhds (isOpen_ball.mem_nhds hz.2) (Ioo_mem_nhds hs'.1 hs'.2))
    have hW := original_horizon_phase_chart_write_continuousAt p _ (((hLocal _ hz.2).2 s hs').1)
    have hMid := ContinuousAt.comp (f := fun w : OriginalHorizonPhase M => (phaseIn p w.raw,s)) hFc hY
    exact (ContinuousAt.comp (f := fun w : OriginalHorizonPhase M => F (phaseIn p w.raw,s))
      hW hMid).continuousWithinAt
  refine ⟨P,U,rfl,hU,hw,hP,τ,?_⟩
  intro t htTime ht
  obtain ⟨hn,hN⟩ := hShift t htTime ht.1 ht.2 s hs'
  exact congrArg OriginalHorizonPhase.mk ((congrArg (phaseOut p) hN).symm.trans (phaseOut_in p hn))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_actual_positive_short_shift_germs
