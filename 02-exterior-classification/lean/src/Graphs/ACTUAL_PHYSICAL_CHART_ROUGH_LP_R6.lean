import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_ROUGH_MEASURE_R2

/-! Restriction of the actual physical L² scalar (or of any vector
slot) to a buffered filling chart, with a quantitative map-measure
bound. No continuity of the finished representative is assumed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

def actualFillingPhysicalChartInverse (e : OpenPartialHomeomorph B SpaceModel) (p : B) :
    SpaceModel→B := by
  classical
  exact e.target.piecewise e.symm (fun _=>p)

omit [T2Space B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_physical_chart_inverse_measurable (e : OpenPartialHomeomorph B SpaceModel) (p : B) :
    Measurable (actualFillingPhysicalChartInverse e p) := by
  classical
  unfold actualFillingPhysicalChartInverse
  exact e.continuousOn_symm.measurable_piecewise continuous_const.continuousOn e.open_target.measurableSet

theorem actualFilling_physical_compact_chart_push_volume
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧
      ((volume : Measure SpaceModel).restrict (A.chart p '' K)).map
        (actualFillingPhysicalChartInverse (A.chart p) p) ≤ C • A.volume := by
  classical
  obtain ⟨m,m₀,M,_,H⟩ := actualFilling_physical_compact_chart_measure_compare A p K Kc Kn Ks
  let e := A.chart p
  let q := actualFillingPhysicalChartInverse e p
  let ν : Measure SpaceModel := volume
  let T := e '' K
  let m' := ENNReal.ofReal m
  have mZ : m'≠0 := (ENNReal.ofReal_pos.mpr m₀).ne'
  have mt : m'≠⊤ := ENNReal.ofReal_ne_top
  have it : m'⁻¹≠⊤ := by
    intro hz
    have a := congrArg (fun x : ℝ≥0∞=>x⁻¹) hz
    exact mZ (by simpa using a)
  refine ⟨m'⁻¹,it,?_⟩
  apply Measure.le_iff.mpr
  intro S SM
  have qM := actualFilling_physical_chart_inverse_measurable e p
  rw [Measure.map_apply qM SM,Measure.smul_apply,Measure.restrict_apply (qM SM)]
  have E : (q ⁻¹' S) ∩ T=e '' (S∩K) := by
    ext y
    constructor
    · rintro ⟨hy,⟨x,hx,rfl⟩⟩
      have E : q (e x)=x := by
        simp [q,actualFillingPhysicalChartInverse,e.map_source (Ks hx),e.left_inv (Ks hx)]
      exact ⟨x,⟨by simpa only [mem_preimage,E] using hy,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hK⟩,rfl⟩
      have E : q (e x)=x := by
        simp [q,actualFillingPhysicalChartInverse,e.map_source (Ks hK),e.left_inv (Ks hK)]
      exact ⟨by simpa only [mem_preimage,E] using hx,⟨x,hK,rfl⟩⟩
  change ν ((q ⁻¹' S)∩T)≤m'⁻¹*A.volume S
  rw [E]
  have L := (H (S∩K) (SM.inter Kc.isClosed.measurableSet) inter_subset_right).1
  calc
    _ = m'⁻¹*(m'*ν (e '' (S∩K))) := by
      rw [←mul_assoc,ENNReal.inv_mul_cancel mZ mt,one_mul]
    _ ≤ m'⁻¹*A.volume (S∩K) := by gcongr
    _ ≤ m'⁻¹ * A.volume S := by
      have J : A.volume (S∩K) ≤ A.volume S := measure_mono (inter_subset_left : S∩K⊆S)
      gcongr

theorem actualFilling_physical_compact_chart_memLp
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source)
    {Y : Type*} [NormedAddCommGroup Y] (u : B→Y) (j : ℝ≥0∞)
    (U : MemLp u j A.volume) :
    MemLp (u∘(A.chart p).symm) j ((volume : Measure SpaceModel).restrict (A.chart p '' K)) := by
  let e := A.chart p
  let q := actualFillingPhysicalChartInverse e p
  let ν := (volume : Measure SpaceModel).restrict (e '' K)
  have qM := actualFilling_physical_chart_inverse_measurable e p
  obtain ⟨C,c,P⟩ := actualFilling_physical_compact_chart_push_volume A p K Kc Kn Ks
  have H : MeasurePreserving q ν (ν.map q) := ⟨qM,rfl⟩
  have J := ((U.smul_measure c).mono_measure P).comp_measurePreserving H
  refine J.ae_eq ?_
  filter_upwards [ae_restrict_mem (nullArea_regular_image_borel e Kc.isClosed.measurableSet Ks)]
    with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  change u (q (e x))=u (e.symm (e x))
  simp [q,actualFillingPhysicalChartInverse,e.map_source (Ks hx)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_push_volume
#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_memLp
