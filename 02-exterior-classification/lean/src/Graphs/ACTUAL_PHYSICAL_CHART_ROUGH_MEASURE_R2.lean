import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3

/-! Actual chart density comparison for rough L² representatives.
The estimate is on all measurable subsets, not merely continuous
test functions, so it applies to the finished Hilbert completion. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

omit [T2Space B] in
theorem actualFilling_physical_chart_measure_as_weight
    (A : ActualSpatialMetricAtlas B) (p : B) (S : Set B)
    (SM : MeasurableSet S) (ST : S⊆(A.chart p).source) :
    A.volume S=
      ∫⁻ y in (A.chart p '' S),ENNReal.ofReal (actualHorizontalChartDensity (A.metric p) y) := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let ν : Measure SpaceModel := volume
  have Tm : MeasurableSet (e '' S) := nullArea_regular_image_borel e SM ST
  have H := congrArg (fun μ : Measure B=>μ S) (A.volume_read p)
  rw [Measure.restrict_apply SM,Measure.restrict_apply SM,inter_eq_self_of_subset_left ST] at H
  rw [H]
  unfold ActualSpatialMetricAtlas.chartVolume
  rw [nullAreaWrittenChartMeasure_apply e p ν ρ SM,inter_eq_self_of_subset_left ST,withDensity_apply _ Tm]

omit [T2Space B] in
theorem actualFilling_physical_compact_chart_measure_compare
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source) :
    ∃ m>0,∃ M≥m,∀ S : Set B,MeasurableSet S→S⊆K→
      ENNReal.ofReal m * (volume : Measure SpaceModel) (A.chart p '' S)≤A.volume S ∧
      A.volume S≤ENNReal.ofReal M * (volume : Measure SpaceModel) (A.chart p '' S) := by
  let e := A.chart p
  let K' := e '' K
  let ρ := actualHorizontalChartDensity (A.metric p)
  have Kc' : IsCompact K' := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  have Kn' : K'.Nonempty := Kn.image _
  have Kt : K'⊆e.target := fun _ ⟨x,hx,h⟩=>h ▸ e.map_source (Ks hx)
  have C := (A.chartDensity_continuousOn p).mono Kt
  obtain ⟨a,ha,haMin⟩ := Kc'.exists_isMinOn Kn' C
  obtain ⟨b,hb,hbMax⟩ := Kc'.exists_isMaxOn Kn' C
  let m := ρ a
  let M := ρ b
  have m₀ : 0<m := Real.sqrt_pos.mpr (A.metricPositive p _ (Kt ha))
  refine ⟨m,m₀,M,hbMax ha,?_⟩
  intro S SM SK
  let T := e '' S
  let ν : Measure SpaceModel := volume
  have Tm : MeasurableSet T := nullArea_regular_image_borel e SM (SK.trans Ks)
  have TK : T⊆K' := image_mono SK
  have H := actualFilling_physical_chart_measure_as_weight A p S SM (SK.trans Ks)
  change A.volume S=∫⁻ y in T,ENNReal.ofReal (ρ y) ∂ν at H
  rw [H]
  have aE : ∀ᵐ y ∂ν.restrict T,y∈T := ae_restrict_mem Tm
  have L := lintegral_mono_ae (aE.mono (fun y hy=>ENNReal.ofReal_le_ofReal (haMin (TK hy))))
  have R := lintegral_mono_ae (aE.mono (fun y hy=>ENNReal.ofReal_le_ofReal (hbMax (TK hy))))
  rw [lintegral_const,Measure.restrict_apply_univ] at L R
  exact ⟨L,R⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_chart_measure_as_weight
#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_measure_compare
