import integration_tod3.RestActualSpatialGlobalCompactStokes
import integration_tod3.RestActualExteriorSphericalStokes

/-! Test a genuine global physical spatial current with a radial
cutoff on the actual selected end. Its compact chart Stokes
contribution is the exact thin-shell angular mean, including its
outward sign. The zero-divergence case has zero spherical flux. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_actual_native_end_cutoff_pairing_reads_same_shell
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M]
    {A : ActualSpatialMetricAtlas M} (W : RestActualSpatialDivergenceField A)
    (p : M) (φ : M→ℝ) (φs : restActualSpatialWrittenSmooth A φ)
    (R a b : ℝ) (aR : R<a) (a0 : 0<a) (ab : a<b) (J : Ix3→SpaceModel→ℝ)
    (Jc : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R))
    (shell : restActualExteriorAnnulus a b⊆(A.chart p).target)
    (native : ∀ y∈(A.chart p).target,∀ i,J i y=
      actualHorizontalChartDensity (A.metric p) y*W.vector p y i)
    (germ : ∀ y∈(A.chart p).target,
      (φ ∘ (A.chart p).symm)=ᶠ[𝓝 y](fun z=>1-restActualExteriorRadialTest a b z))
    (off : ∀ x∉(A.chart p).source,W.pairing φ x=0) :
    (∫ x,W.pairing φ x ∂A.volume)= -restActualExteriorAngularAverage J a b := by
  let e := A.chart p
  let χ := restActualExteriorRadialTest a b
  let ρ := actualHorizontalChartDensity (A.metric p)
  let F := actualMPCurrentTest J χ
  have Cχ : ContDiff ℝ 1 χ := (actual_MP_distance_rise_smooth 0 a b a0 ab).of_le (by simp)
  have src : MeasurableSet e.source := e.open_source.measurableSet
  have tgt : MeasurableSet e.target := e.open_target.measurableSet
  have P : e.source.indicator (W.pairing φ)=W.pairing φ := by
    funext x
    by_cases hx : x∈e.source
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,off x hx]
  have Q : e.target.indicator (fun y=> -F y)=fun y=> -F y := by
    funext y
    by_cases hy : y∈e.target
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      have t : y∉restActualExteriorAnnulus a b := fun h=>hy (shell h)
      have E : fderiv ℝ χ y=0 := actual_MP_distance_rise_fderiv_off_closed_shell 0 y a b a0 ab
        (by change ‖y‖∉Icc a b at t; rwa [sub_zero])
      unfold F actualMPCurrentTest normCutSpatialPartial
      rw [E]
      simp only [zero_apply,zero_mul,Finset.sum_const_zero,neg_zero]
  have dd (y : SpaceModel) (hy : y∈e.target) :
      ρ y*W.pairing φ (e.symm y)= -F y := by
    have D := W.pairing_read_in_any_chart φ φs p (e.symm y) (e.map_target hy)
    change W.pairing φ (e.symm y)=
      (fderiv ℝ (φ ∘ e.symm) (e (e.symm y))) (W.vector p (e (e.symm y))) at D
    rw [e.right_inv hy,(germ y hy).fderiv_eq] at D
    have A := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).sub
      ((Cχ.differentiable one_ne_zero y).hasFDerivAt)
    change HasFDerivAt (fun z=>1-χ z) _ y at A
    rw [A.fderiv,zero_sub,neg_apply] at D
    rw [D]
    unfold F actualMPCurrentTest normCutSpatialPartial
    rw [show (fderiv ℝ χ y) (W.vector p y)=
        ∑ i : Ix3,W.vector p y i*(fderiv ℝ χ y) (endUnitAxis i) from by
      conv_lhs => rw [←sum_smul_endUnitAxis (W.vector p y)]
      simp only [map_sum,map_smul,smul_eq_mul]]
    simp_rw [native y hy, mul_neg,Finset.mul_sum]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  obtain ⟨_,I⟩ := rest_actual_exterior_shell_test_is_exact_angular_average R a b J aR a0 ab Jc
  calc
    _=(∫ x in e.source,W.pairing φ x ∂A.volume) := by rw [←integral_indicator src,P]
    _=(∫ y in e.target,ρ y*W.pairing φ (e.symm y)) := by
      rw [A.volume_chart_integral p src (Subset.refl _) _ (W.pairing_continuous φ φs).measurable]
      change (∫ y in e '' e.source,ρ y*W.pairing φ (e.symm y))=_
      rw [e.image_source_eq_target]
    _=(∫ y in e.target,-F y) := setIntegral_congr_fun tgt dd
    _=(∫ y,-F y) := by rw [←integral_indicator tgt,Q]
    _=_ := by rw [integral_neg,I]

theorem rest_actual_zero_thin_shell_means_force_true_sphere_zero
    (R r : ℝ) (rR : R<r) (r0 : 0<r) (J : Ix3→SpaceModel→ℝ)
    (C : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R))
    (Z : ∀ n : ℕ,restActualExteriorAngularAverage J r (r+((n:ℝ)+2)⁻¹)=0) :
    restActualExteriorAngularFlux J r=0 := by
  have H := rest_actual_exterior_angular_average_thin_limit R r rR r0 J C
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(Z n).symm))

#print axioms rest_actual_native_end_cutoff_pairing_reads_same_shell
#print axioms rest_actual_zero_thin_shell_means_force_true_sphere_zero
end
end EMClassification.Tod3.RestHarmonic
