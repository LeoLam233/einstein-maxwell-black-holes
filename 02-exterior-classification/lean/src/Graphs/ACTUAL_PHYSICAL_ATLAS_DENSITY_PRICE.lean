import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3

/-! On a real compact chart buffer, the determinant density gives
uniform quantitative comparison, not just equivalence of null
sets. These constants are chosen before the approximate scalar,
and the physical norm uses the actual single atlas volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]

theorem actualGraph_physical_chart_compact_density_price
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (cK : IsCompact K) (nK : K.Nonempty) (sK : K⊆(A.chart p).source) :
    ∃ m>0,∃ M≥m,∀ u : B→ℝ,Continuous u →
      let T := A.chart p '' K
      let Q := ∫ y in T,(u ((A.chart p).symm y))^2
      m*Q ≤ (∫ x in K,u x^2 ∂A.volume) ∧ (∫ x in K,u x^2 ∂A.volume)≤M*Q := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let W := e '' K
  have wC : IsCompact W := cK.image_of_continuousOn (e.continuousOn.mono sK)
  have wN : W.Nonempty := nK.image _
  have wT : W⊆e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (sK hx)
  have rhoC := (A.chartDensity_continuousOn p).mono wT
  obtain ⟨a,ha,amin⟩ := wC.exists_isMinOn wN rhoC
  obtain ⟨b,hb,bmax⟩ := wC.exists_isMaxOn wN rhoC
  let m := ρ a
  let M := ρ b
  have m₀ : 0<m := Real.sqrt_pos.mpr (A.metricPositive p _ (wT ha))
  refine ⟨m,m₀,M,bmax ha,?_⟩
  intro u uc T Q
  let U := fun y=>u (e.symm y)^2
  have uC : ContinuousOn U W := (uc.comp_continuousOn (e.continuousOn_symm.mono wT)).pow _
  have wB : MeasurableSet W := wC.isClosed.measurableSet
  have I : IntegrableOn (fun y=>ρ y*U y) W volume := (rhoC.mul uC).integrableOn_compact wC
  have km : IntegrableOn (fun y=>m*U y) W volume := (continuousOn_const.mul uC).integrableOn_compact wC
  have kM : IntegrableOn (fun y=>M*U y) W volume := (continuousOn_const.mul uC).integrableOn_compact wC
  have E := A.volume_chart_integral p cK.isClosed.measurableSet sK (fun x=>u x^2) (uc.measurable.pow_const _)
  change (∫ x in K,u x^2 ∂A.volume)=∫ y in W,ρ y*U y at E
  rw [E]
  have L := setIntegral_mono_on km I wB (fun x hx=>mul_le_mul_of_nonneg_right (amin hx) (sq_nonneg _))
  have R := setIntegral_mono_on I kM wB (fun x hx=>mul_le_mul_of_nonneg_right (bmax hx) (sq_nonneg _))
  rw [integral_const_mul] at L R
  exact ⟨L,R⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_physical_chart_compact_density_price
