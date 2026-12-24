import TOD6_ACTUAL_TIME_REVERSE_CAUSAL_FOUNDATION_R2

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem horizon_actual_neg_futureTimelike_iff (g : MetricField M) (V : (x : M) → TVec x)
    (x : M) (u : TVec x) :
    FutureTimelike g (fun p => -V p) x (-u) ↔ FutureTimelike g V x u := by
  simp only [FutureTimelike,map_neg,neg_apply,neg_neg]

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem horizon_actual_endK_neg (g : MetricField M) (ι : SpaceModel → M)
    (n : (x : SpaceModel) → TVec (ι x)) :
    endK g ι (fun x => -n x) = -endK g ι n := by
  funext x
  ext i j
  let E := extChartAt STModel (ι x)
  let U : SpaceTimeModel := mfderiv STModel STModel E (ι x) (n x)
  let U' : SpaceTimeModel := mfderiv STModel STModel E (ι x) (-n x)
  have hU : U' = -U := map_neg _ _
  change secondCoord (coordTensor g (ι x)) (E ∘ ι) (fun _ => U') x i j =
    -secondCoord (coordTensor g (ι x)) (E ∘ ι) (fun _ => U) x i j
  rw [hU]
  simp only [secondCoord,PiLp.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib,neg_neg]
theorem horizon_derivative_falloff_neg {R α : ℝ} {k : ℕ} {f : SpaceModel → ℝ}
    (h : DerivativeFalloff R α k f) : DerivativeFalloff R α k (-f) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro X hX j hj
  rw [iteratedFDeriv_neg]
  change ‖-(iteratedFDeriv ℝ j f X)‖ ≤ _
  rw [norm_neg]
  exact h X hX j hj

def horizon_actual_cut_reverse (g : MetricField M) (V : (x : M) → TVec x)
    (Q : OriginalCut (S:=S) g V) : OriginalCut (S:=S) g (fun x => -V x) where
  inclusion := Q.inclusion
  embedding := Q.embedding
  smooth := Q.smooth
  connected := Q.connected
  acausal := by
    intro p hp q hq h
    have h' : CausalReach g V q p := by
      simpa only [neg_neg] using horizon_actual_causalReach_reverse g (fun x => -V x) h
    exact (Q.acausal q hq p hp h').symm
  spacelike := Q.spacelike

def horizon_actual_end_reverse (g : MetricField M) (V : (x : M) → TVec x)
    {j : S → M} (E : OriginalAsymptoticEnd g V j) :
    OriginalAsymptoticEnd g (fun x => -V x) j where
  ι := E.ι
  R₀ := E.R₀
  R₀_pos := E.R₀_pos
  embedded := E.embedded
  smooth := E.smooth
  site := E.site
  site_open := E.site_open
  cutChart := E.cutChart
  cutChartInverse := E.cutChartInverse
  chartTo := E.chartTo
  chartInv := E.chartInv
  chartLeft := E.chartLeft
  chartRight := E.chartRight
  chartSmooth := E.chartSmooth
  chartInverseSmooth := E.chartInverseSmooth
  sameCut := E.sameCut
  normal := fun x => -E.normal x
  normal_actual := by
    intro x hx
    obtain ⟨hN,hT,hOrth⟩ := E.normal_actual x hx
    exact ⟨by simpa only [map_neg,neg_apply,neg_neg] using hN,
      (horizon_actual_neg_futureTimelike_iff g V _ _).mpr hT,
      fun a => by simpa only [map_neg,neg_apply,neg_eq_zero] using neg_eq_zero.mpr (hOrth a)⟩
  exponent := E.exponent
  af := by
    rw [horizon_actual_endK_neg]
    refine ⟨E.af.1,E.af.2.1,?_⟩
    intro i j
    exact horizon_derivative_falloff_neg (E.af.2.2 i j)

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem horizon_actual_reverse_flow_generates
    (φ : StationaryFlow M) (T : (x : M) → TVec x) (h : Generates φ T) :
    Generates (horizon_actual_stationary_flow_reverse φ) (fun x => -T x) := by
  intro x
  let c := fun t : ℝ => φ.eval t x
  let α := positiveAffineCut 0 (-1)
  have hA : α = fun t : ℝ => -t := by funext t; simp [α,positiveAffineCut]
  have hAs : ContMDiff RModel RModel ∞ α := by
    rw [hA]
    exact contDiff_neg.contMDiff
  change ContMDiff RModel STModel ∞ (fun t => φ.eval (-t) x) ∧ _
  constructor
  · have hC := (h x).1.comp hAs
    change ContMDiff RModel STModel ∞ (c ∘ fun t : ℝ => -t)
    rw [← hA]
    exact hC
  · intro t
    have hC := (h x).1.mdifferentiableAt (by norm_num : (∞ : WithTop ENat) ≠ 0)
      (x:=α t)
    have hVel := velocity_positiveAffineCut c 0 (-1) t hC
    change velocity (fun s => φ.eval (-s) x) t = -T (φ.eval (-t) x)
    change velocity (c ∘ fun s : ℝ => -s) t = -T (c (-t))
    rw [← hA]
    change velocity (c ∘ α) t = ((-1:ℝ)-0) • velocity c (α t) at hVel
    rw [hVel, sub_zero,neg_one_smul]
    have hV : velocity c (α t) = T (c (α t)) := (h x).2 (α t)
    rw [hV,hA]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Time reversal keeps the original physical fields and labels, and
changes the signs of the stationary generator and chosen normals.
The actual DOC is the same set. -/
def horizonTimeReverse : ClassificationInput (M:=M) (S:=S) where
  hausdorff := H.hausdorff
  secondCountable := H.secondCountable
  g := H.g
  F := H.F
  g_smooth := H.g_smooth
  F_smooth := H.F_smooth
  lorentz := H.lorentz
  F_alt := H.F_alt
  timeDirection := fun x => -H.timeDirection x
  direction_continuous := actualContinuousDirection_neg _ H.direction_continuous
  timelike_direction x := by simpa only [map_neg,neg_apply,neg_neg] using H.timelike_direction x
  T := fun x => -H.T x
  flow := horizon_actual_stationary_flow_reverse H.flow
  flow_smooth := by
    have hNeg : ContMDiff RModel RModel ∞ (fun t : ℝ => -t) := contDiff_neg.contMDiff
    exact H.flow_smooth.comp ((hNeg.comp contMDiff_fst).prodMk contMDiff_snd)
  complete_generator := horizon_actual_reverse_flow_generates _ _ H.complete_generator
  metric_stationary t := H.metric_stationary (-t)
  field_stationary t := H.field_stationary (-t)
  equations := H.equations
  cut := horizon_actual_cut_reverse H.g H.timeDirection H.cut
  selectedEnd := horizon_actual_end_reverse H.g H.timeDirection H.selectedEnd
  R := H.R
  beyond_original_radius := H.beyond_original_radius
  future_tail x hx := (horizon_actual_neg_futureTimelike_iff H.g H.timeDirection _ _).mpr (H.future_tail x hx)
  closure_with_boundary := H.closure_with_boundary
  compact_part := H.compact_part
  compact_part_compact := H.compact_part_compact
  endCount := H.endCount
  finiteEnds i := horizon_actual_end_reverse H.g H.timeDirection (H.finiteEnds i)
  cover_closure := H.cover_closure
  end_tails_disjoint := H.end_tails_disjoint
  globally_hyperbolic := by
    rw [horizon_DInfinity_reverse]
    exact horizon_actual_GH_reverse _ _ H.globally_hyperbolic
  horizon_nonempty := by rw [horizon_DInfinity_reverse]; exact H.horizon_nonempty
  slice_edge_exterior := by rw [horizon_DInfinity_reverse]; exact H.slice_edge_exterior

theorem horizonTimeReverse_outside : H.horizonTimeReverse.outside = H.outside :=
  horizon_DInfinity_reverse H.g H.timeDirection H.flow H.selectedEnd.ι H.R

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.horizon_actual_end_reverse
#print axioms EMClassification.ClassificationInput.horizonTimeReverse
#print axioms EMClassification.ClassificationInput.horizonTimeReverse_outside
