import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_PUSH_FORWARD_R2
import TOD4_GRAPH_ACTUAL_FILLING_L2_EXTENSION_OPERATORS_R2

/-! Lift the original compact-coordinate L² approximation back to
the same physical Hilbert scalar. The complete representative is
zero off the selected compact support and reads the original
written value on it, including rough finite-rank step functions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_physical_compact_chart_has_bounded_L2_lift
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source) :
    ∃ R : Lp ℝ 2 ((volume : Measure SpaceModel).restrict (A.chart p '' K))→L[ℝ] Lp ℝ 2 A.volume,
      ∀ u, (R u : B→ℝ)=ᵐ[A.volume] K.indicator (fun x=>u (A.chart p x)) := by
  classical
  let e := A.chart p
  let ν := (volume : Measure SpaceModel).restrict (e '' K)
  let μ := A.volume
  let η := μ.restrict K
  let q := actualFillingPhysicalChartForward e
  let hK := Kc.isClosed.measurableSet
  obtain ⟨A0,H0,HA⟩ := actualFilling_physical_compact_chart_forward_volume A p K Kc Kn Ks
  have qM : Measurable q := actualFilling_physical_chart_forward_measurable e
  let M : MeasurePreserving q η (η.map q) := ⟨qM,rfl⟩
  let L : Lp ℝ 2 ν→L[ℝ] Lp ℝ 2 (η.map q) := Lp.LpToLpOfMeasureLeSMul H0 HA
  let C := actualFillingL2ComposePreserving η (η.map q) q M
  let J := actualFillingL2ExtendZero μ K hK
  let R := J.comp (C.comp L)
  refine ⟨R,?_⟩
  intro u
  have t : (L u : SpaceModel→ℝ)=ᵐ[η.map q] (u : SpaceModel→ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul H0 HA u
  have w : (C (L u) : B→ℝ)=ᵐ[η] ((u : SpaceModel→ℝ) ∘ q) :=
    (actualFilling_L2_compose_reads_exactly η (η.map q) q M (L u)).trans
      (M.quasiMeasurePreserving.ae_eq_comp t)
  have w' : (C (L u) : B→ℝ)=ᵐ[η] (fun x=>u (e x)) := by
    refine w.trans ?_
    filter_upwards [ae_restrict_mem hK] with x hx
    change u (actualFillingPhysicalChartForward e x)=u (e x)
    rw [actualFilling_physical_chart_forward_same_on_source e x (Ks hx)]
  exact (actualFilling_L2_extend_zero_reads_exactly μ K hK (C (L u))).trans
    (actualFilling_indicator_preserves_restricted_ae μ K hK _ _ w')

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_has_bounded_L2_lift