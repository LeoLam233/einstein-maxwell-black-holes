import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_ROUGH_LP_R6

/-! A true compact chart pushes the single physical volume
forward to a measure bounded by the actual chart Lebesgue
measure. This is the reverse estimate used to lift finite rank
Euclidean approximants back into the compact filling. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

def actualFillingPhysicalChartForward (e : OpenPartialHomeomorph B SpaceModel) :
    B→SpaceModel := by
  classical
  exact e.source.piecewise e (fun _=>0)

omit [T2Space B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_physical_chart_forward_measurable (e : OpenPartialHomeomorph B SpaceModel) :
    Measurable (actualFillingPhysicalChartForward e) := by
  classical
  unfold actualFillingPhysicalChartForward
  exact e.continuousOn.measurable_piecewise continuous_const.continuousOn e.open_source.measurableSet

omit [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_physical_chart_forward_same_on_source
    (e : OpenPartialHomeomorph B SpaceModel) (x : B) (hx : x∈e.source) :
    actualFillingPhysicalChartForward e x=e x := by
  classical
  exact piecewise_eq_of_mem _ _ _ hx

theorem actualFilling_physical_compact_chart_forward_volume
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧
      (A.volume.restrict K).map (actualFillingPhysicalChartForward (A.chart p))≤
        C • ((volume : Measure SpaceModel).restrict (A.chart p '' K)) := by
  classical
  obtain ⟨m,_,M,_,H⟩ := actualFilling_physical_compact_chart_measure_compare A p K Kc Kn Ks
  let e := A.chart p
  let q := actualFillingPhysicalChartForward e
  let T := e '' K
  let μ := A.volume
  let ν : Measure SpaceModel := volume
  refine ⟨ENNReal.ofReal M,ENNReal.ofReal_ne_top,?_⟩
  apply Measure.le_iff.mpr
  intro S SM
  have qM := actualFilling_physical_chart_forward_measurable e
  rw [Measure.map_apply qM SM,Measure.smul_apply,Measure.restrict_apply (qM SM),Measure.restrict_apply SM]
  have E : e '' ((q ⁻¹' S)∩K)=S∩T := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hK⟩,rfl⟩
      change actualFillingPhysicalChartForward e x∈S at hx
      rw [actualFilling_physical_chart_forward_same_on_source e x (Ks hK)] at hx
      exact ⟨hx,x,hK,rfl⟩
    · rintro ⟨hy,⟨x,hx,rfl⟩⟩
      refine ⟨x,⟨?_,hx⟩,rfl⟩
      change actualFillingPhysicalChartForward e x∈S
      rw [actualFilling_physical_chart_forward_same_on_source e x (Ks hx)]
      exact hy
  have J := (H ((q ⁻¹' S)∩K) ((qM SM).inter Kc.isClosed.measurableSet) inter_subset_right).2
  change μ ((q ⁻¹' S)∩K)≤ENNReal.ofReal M*ν (S∩T)
  rwa [E] at J

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_chart_forward_same_on_source
#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_forward_volume