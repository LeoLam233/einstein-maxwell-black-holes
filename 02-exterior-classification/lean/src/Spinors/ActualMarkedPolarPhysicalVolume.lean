import integration_tod3.SpinActualPolarLogVolume
import integration_tod3.SpinActualMarkedWeightedRayRigidity

/-! Comparing real measures on one same registered tail chart.
The left measure is genuine spherical Haar times logarithmic
length and the right measure is the globally glued physical h-volume. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Metric Tod4 SpinClifford
open scoped Topology ContDiff BigOperators ENNReal NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

abbrev actualSpinAngularMeasure : Measure GraphUnitSphere :=
  (volume : Measure SpaceModel).toSphere

def actualMarkedPolarRayMap (A : ActualSpatialMetricAtlas M) (p : M) :
    GraphUnitSphere×ℝ→M :=
  nullAreaChartExtension (A.chart p) p ∘ actualSpinPolarLog

omit [Nonempty M] [SecondCountableTopology M] in
theorem actual_marked_polar_ray_map_measurable (A : ActualSpatialMetricAtlas M) (p : M) :
    Measurable (actualMarkedPolarRayMap A p) :=
  (nullAreaChartExtension_measurable (A.chart p) p).comp actual_spinPolarLog_measurable

theorem actual_marked_polar_ray_pushforward_le_true_volume
    (A : ActualSpatialMetricAtlas M) (p : M) (s₀ : ℝ)
    (tail : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→y∈(A.chart p).target)
    (density : ∀ y : SpaceModel,Real.exp s₀≤‖y‖→
      (1:ℝ)/2≤‖y‖^3*actualHorizontalChartDensity (A.metric p) y) :
    Measure.map (actualMarkedPolarRayMap A p)
      (actualSpinAngularMeasure.prod (volume.restrict (Ici s₀)))≤
      (2:ℝ≥0∞) • A.volume := by
  classical
  let e := A.chart p
  let Ψ := actualMarkedPolarRayMap A p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let μ := actualSpinAngularMeasure
  let ν := μ.prod (volume.restrict (Ici s₀))
  let ν₀ : Measure (GraphUnitSphere×ℝ) := μ.prod volume
  have Ψm := actual_marked_polar_ray_map_measurable A p
  apply Measure.le_iff.mpr
  intro U Um
  let G := e '' (U∩e.source)
  have Gs : G⊆e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source hx.2
  have Gm := nullArea_regular_image_borel e (Um.inter e.open_source.measurableSet)
    (inter_subset_right : U∩e.source⊆e.source)
  let F : SpaceModel→ℝ≥0∞ := G.indicator (fun y=>ENNReal.ofReal (ρ y))
  have Fm : Measurable F := by
    change Measurable (G.piecewise (fun y=>ENNReal.ofReal (ρ y)) (fun _=>0))
    exact (ENNReal.continuous_ofReal.comp_continuousOn ((A.chartDensity_continuousOn p).mono Gs)).measurable_piecewise
      continuous_const.continuousOn Gm
  have Our : (∫⁻ y,F y)=(A.volume.restrict e.source) U := by
    rw [A.volume_read p,Measure.restrict_apply Um,ActualSpatialMetricAtlas.chartVolume,
      nullAreaWrittenChartMeasure_apply e p volume ρ (Um.inter e.open_source.measurableSet)]
    rw [show e '' ((U∩e.source)∩e.source)=G by simp [G,inter_assoc]]
    rw [withDensity_apply _ Gm]
    exact lintegral_indicator Gm _
  let J : GraphUnitSphere×ℝ→ℝ≥0∞ :=
    fun z=>ENNReal.ofReal ((Real.exp z.2)^3)*F (actualSpinPolarLog z)
  have Jm : Measurable J :=
    (((Real.continuous_exp.measurable.comp measurable_snd).pow_const _).ennreal_ofReal).mul
      (Fm.comp actual_spinPolarLog_measurable)
  let P : Set (GraphUnitSphere×ℝ) := Ψ ⁻¹' U
  have Pm : MeasurableSet P := Um.preimage Ψm
  have inside : ∀ᵐ z ∂ν,z.2∈Ici s₀ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.preimage measurable_snd)).2
      (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ici)
  have H : (∫⁻ z,P.indicator 1 z ∂ν)≤∫⁻ z,2*J z ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [inside] with z hz
    by_cases hzU : z∈P
    · rw [indicator_of_mem hzU]
      let y := actualSpinPolarLog z
      have low : Real.exp s₀≤‖y‖ := by
        rw [actual_spinPolarLog_radius]
        exact Real.exp_le_exp.mpr hz
      have t := tail y low
      have eq : Ψ z=e.symm y := by
        unfold Ψ actualMarkedPolarRayMap nullAreaChartExtension
        exact piecewise_eq_of_mem _ _ _ t
      have src : Ψ z∈e.source := eq ▸ e.map_target t
      have im : y∈G := ⟨Ψ z,⟨hzU,src⟩, by rw [eq,e.right_inv t]⟩
      have Pρ := density y low
      rw [actual_spinPolarLog_radius] at Pρ
      change (1:ℝ≥0∞)≤2*(ENNReal.ofReal ((Real.exp z.2)^3)*F y)
      rw [show F y=ENNReal.ofReal (ρ y) from indicator_of_mem im _,
        ←ENNReal.ofReal_mul (by positivity : 0≤(Real.exp z.2)^3),
        show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith only [Pρ]
    · rw [indicator_of_notMem hzU]
      exact bot_le
  have T : (∫⁻ z,2*J z ∂ν)≤∫⁻ z,2*J z ∂ν₀ := by
    have Lm : Measurable (fun z=>(2:ℝ≥0∞)*J z) := measurable_const.mul Jm
    change (∫⁻ z,2*J z ∂(μ.prod (volume.restrict (Ici s₀))))≤∫⁻ z,2*J z ∂(μ.prod volume)
    rw [lintegral_prod _ Lm.aemeasurable,lintegral_prod _ Lm.aemeasurable]
    apply lintegral_mono
    intro a
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  change Measure.map Ψ ν U≤(2 • A.volume) U
  rw [Measure.map_apply Ψm Um,Measure.smul_apply]
  change ν P≤2*A.volume U
  rw [←lintegral_indicator_one Pm]
  refine H.trans (T.trans ?_)
  rw [lintegral_const_mul _ Jm,←actual_spin_polar_log_lintegral_three F Fm,Our]
  gcongr
  exact Measure.restrict_le_self

#print axioms actual_marked_polar_ray_map_measurable
#print axioms actual_marked_polar_ray_pushforward_le_true_volume
end
end EMClassification.Tod3.SpinEnd