import integration_tod3.SpinActualWrittenVolumeAETransfer
import integration_tod3.SpinActualMarkedHilbertLocalL2

/-! Quantitative physical/Cartesian L² equivalence on one
compact chart closure. The density comes from the same h, and
a uniform local lower bound is extracted by compactness. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10600000

variable {M : Type*} [TopologicalSpace M]

theorem ActualSpatialMetricAtlas.actual_density_has_positive_compact_comparison
    (A : ActualSpatialMetricAtlas M) (p : M) {K : Set SpaceModel}
    (Kc : IsCompact K) (sub : K⊆(A.chart p).target) :
    ∃ d D : ℝ,0<d ∧ 0<D ∧ ∀ y∈K,
      d≤actualHorizontalChartDensity (A.metric p) y ∧
      actualHorizontalChartDensity (A.metric p) y≤D := by
  let ρ := actualHorizontalChartDensity (A.metric p)
  by_cases ne : K.Nonempty
  · have C := (A.chartDensity_continuousOn p).mono sub
    obtain ⟨q,hq,Q⟩ := Kc.exists_isMinOn (f:=ρ) ne C
    obtain ⟨r,hr,R⟩ := Kc.exists_isMaxOn (f:=ρ) ne C
    exact ⟨ρ q,ρ r,Real.sqrt_pos.mpr (A.metricPositive p q (sub hq)),
      Real.sqrt_pos.mpr (A.metricPositive p r (sub hr)),fun _ hy=>⟨Q hy,R hy⟩⟩
  · exact ⟨1,1,one_pos,one_pos,fun y hy=>(ne ⟨y,hy⟩).elim⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

theorem ActualSpatialMetricAtlas.actual_same_physical_compact_chart_nonnegative_via_density
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (Um : MeasurableSet U) (sub : U⊆(A.chart p).target)
    (d : ℝ) (d₀ : 0<d) (low : ∀ y∈U,d≤actualHorizontalChartDensity (A.metric p) y)
    (w : M→ℝ) (wm : Measurable w) (w₀ : ∀ x∈A.physicalImage p U,0≤w x)
    (I : IntegrableOn w (A.physicalImage p U) A.volume) :
    IntegrableOn (w ∘ (A.chart p).symm) U MeasureTheory.volume ∧
    (∫ y in U,w ((A.chart p).symm y))≤
      d⁻¹*(∫ x in A.physicalImage p U,w x ∂A.volume) := by
  let e := A.chart p
  let g := nullAreaChartExtension e p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let μ := (MeasureTheory.volume : Measure SpaceModel).restrict U
  let W := (A.writtenVolume p).restrict U
  let v := w ∘ g
  have MP := A.writtenWindow_measurePreserving p Um sub
  have vm : Measurable v := wm.comp MP.measurable
  have V : Integrable v W := MP.integrable_comp_of_integrable I
  have E : W=μ.withDensity (fun y=>ENNReal.ofReal (ρ y)) := restrict_withDensity Um _
  rw [E] at V
  have ρm : AEMeasurable (fun y=>ENNReal.ofReal (ρ y)) μ :=
    (((A.chartDensity_continuousOn p).mono sub).aemeasurable Um).ennreal_ofReal
  have ρf : ∀ᵐ y ∂μ,ENNReal.ofReal (ρ y)<⊤ := ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
  have ρ₀ (y : SpaceModel) : 0≤ρ y := Real.sqrt_nonneg _
  have Vρ : Integrable (fun y=>ρ y*v y) μ := by
    have Y := (integrable_withDensity_iff_integrable_smul₀' ρm ρf).mp V
    simpa only [ENNReal.toReal_ofReal (ρ₀ _),smul_eq_mul] using Y
  have eq (y : SpaceModel) (hy : y∈U) : g y=e.symm y :=
    actual_native_chartExtension_reads_target e p (sub hy)
  have vp (y : SpaceModel) (hy : y∈U) : 0≤v y := by
    change 0≤w (g y)
    rw [eq y hy]
    exact w₀ _ ⟨y,hy,rfl⟩
  have P (y : SpaceModel) (hy : y∈U) : v y≤d⁻¹*(ρ y*v y) :=
    (le_inv_mul_iff₀ d₀).2 (mul_le_mul_of_nonneg_right (low y hy) (vp y hy))
  have VI : Integrable v μ := (Vρ.const_mul d⁻¹).mono' vm.aestronglyMeasurable
    ((ae_restrict_mem Um).mono fun y hy=>by
      rw [Real.norm_of_nonneg (vp y hy)]
      exact P y hy)
  have Wet : (∫ y,v y ∂W)=∫ y,ρ y*v y ∂μ := by
    have Rm : AEMeasurable (fun y=>(ρ y).toNNReal) μ :=
      (((A.chartDensity_continuousOn p).mono sub).aemeasurable Um).real_toNNReal
    rw [E]
    change (∫ y,v y ∂μ.withDensity (fun y=>((ρ y).toNNReal : ℝ≥0∞)))=_
    rw [integral_withDensity_eq_integral_smul₀ Rm]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by
      change ((ρ y).toNNReal:ℝ)*v y=ρ y*v y
      rw [Real.coe_toNNReal _ (ρ₀ y)])
  have Ip : (∫ y,v y ∂W)=∫ x in A.physicalImage p U,w x ∂A.volume := by
    change (∫ y,w (g y) ∂W)=_
    rw [←MP.map_eq,integral_map MP.measurable.aemeasurable wm.aestronglyMeasurable]
  have aeq : v=ᵐ[μ](w ∘ e.symm) :=
    (ae_restrict_mem Um).mono fun y h=>congrArg w (eq y h)
  refine ⟨VI.congr aeq,?_⟩
  change (∫ y,(w ∘ e.symm) y ∂μ)≤_
  rw [←integral_congr_ae aeq,←Ip,Wet,←integral_const_mul]
  exact integral_mono_ae VI (Vρ.const_mul d⁻¹) ((ae_restrict_mem Um).mono P)

#print axioms ActualSpatialMetricAtlas.actual_density_has_positive_compact_comparison
#print axioms ActualSpatialMetricAtlas.actual_same_physical_compact_chart_nonnegative_via_density
end
end EMClassification.Tod3.SpinClifford
