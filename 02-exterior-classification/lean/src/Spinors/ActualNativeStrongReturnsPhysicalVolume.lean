import integration_tod3.SpinActualNativeCompactVolumeComparison

/-! Transport strong convergence from a native Lebesgue cube
back to the true physical volume of that exact chart window.
This is the reverse quantitative comparison, using the upper
bound of the same determinant density. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9300000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M]

theorem ActualSpatialMetricAtlas.actual_compact_native_strong_price_pushes_to_true_volume
    (A : ActualSpatialMetricAtlas M) (p : M) {U : Set SpaceModel}
    (Um : MeasurableSet U) (sub : U⊆(A.chart p).target)
    (D : ℝ) (up : ∀ y∈U,actualHorizontalChartDensity (A.metric p) y≤D)
    (w : M→ℝ) (wm : Measurable w) (w₀ : ∀ x∈A.physicalImage p U,0≤w x)
    (I : IntegrableOn (w ∘ (A.chart p).symm) U MeasureTheory.volume) :
    IntegrableOn w (A.physicalImage p U) A.volume ∧
    (∫ x in A.physicalImage p U,w x ∂A.volume)≤D*(∫ y in U,w ((A.chart p).symm y)) := by
  let e := A.chart p
  let g := nullAreaChartExtension e p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let μ := (MeasureTheory.volume : Measure SpaceModel).restrict U
  let W := (A.writtenVolume p).restrict U
  let v := w ∘ g
  have MP := A.writtenWindow_measurePreserving p Um sub
  have vm : Measurable v := wm.comp MP.measurable
  have E : W=μ.withDensity (fun y=>ENNReal.ofReal (ρ y)) := restrict_withDensity Um _
  have ρm : AEMeasurable (fun y=>ENNReal.ofReal (ρ y)) μ :=
    (((A.chartDensity_continuousOn p).mono sub).aemeasurable Um).ennreal_ofReal
  have ρf : ∀ᵐ y ∂μ,ENNReal.ofReal (ρ y)<⊤ := ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
  have ρ₀ (y : SpaceModel) : 0≤ρ y := Real.sqrt_nonneg _
  have vp (y : SpaceModel) (hy : y∈U) : 0≤v y := by
    change 0≤w (g y)
    rw [show g y=e.symm y from actual_native_chartExtension_reads_target e p (sub hy)]
    exact w₀ _ ⟨y,hy,rfl⟩
  have eq : v=ᵐ[μ](w ∘ e.symm) :=
    (ae_restrict_mem Um).mono fun y hy=>congrArg w (actual_native_chartExtension_reads_target e p (sub hy))
  have Vi : Integrable v μ := I.congr eq.symm
  have c (y : SpaceModel) (hy : y∈U) : ρ y*v y≤D*v y :=
    mul_le_mul_of_nonneg_right (up y hy) (vp y hy)
  have Rm : AEMeasurable ρ μ := ((A.chartDensity_continuousOn p).mono sub).aemeasurable Um
  have Rv : Integrable (fun y=>ρ y*v y) μ :=
    (Vi.const_mul D).mono' (Rm.aestronglyMeasurable.mul vm.aestronglyMeasurable)
      ((ae_restrict_mem Um).mono fun y hy=>by
        rw [Real.norm_of_nonneg (mul_nonneg (ρ₀ y) (vp y hy))]
        exact c y hy)
  have WV : Integrable v W := by
    rw [E]
    apply (integrable_withDensity_iff_integrable_smul₀' ρm ρf).mpr
    simpa only [ENNReal.toReal_ofReal (ρ₀ _),smul_eq_mul] using Rv
  have Wi : IntegrableOn w (A.physicalImage p U) A.volume := by
    change Integrable w (A.volume.restrict (A.physicalImage p U))
    rw [←MP.map_eq]
    exact (integrable_map_measure wm.aestronglyMeasurable MP.measurable.aemeasurable).mpr WV
  have Vρ : (∫ y,v y ∂W)=∫ y,ρ y*v y ∂μ := by
    have N : AEMeasurable (fun y=>(ρ y).toNNReal) μ := Rm.real_toNNReal
    rw [E]
    change (∫ y,v y ∂μ.withDensity (fun y=>((ρ y).toNNReal : ℝ≥0∞)))=_
    rw [integral_withDensity_eq_integral_smul₀ N]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by
      change ((ρ y).toNNReal:ℝ)*v y=ρ y*v y
      rw [Real.coe_toNNReal _ (ρ₀ y)])
  have Ip : (∫ y,v y ∂W)=∫ x in A.physicalImage p U,w x ∂A.volume := by
    change (∫ y,w (g y) ∂W)=_
    rw [←MP.map_eq,integral_map MP.measurable.aemeasurable wm.aestronglyMeasurable]
  refine ⟨Wi,?_⟩
  change _≤D*(∫ y,(w ∘ e.symm) y ∂μ)
  rw [←Ip,Vρ,←integral_congr_ae eq,←integral_const_mul]
  exact integral_mono_ae Rv (Vi.const_mul D) ((ae_restrict_mem Um).mono c)

#print axioms ActualSpatialMetricAtlas.actual_compact_native_strong_price_pushes_to_true_volume
end
end EMClassification.Tod3.SpinClifford
