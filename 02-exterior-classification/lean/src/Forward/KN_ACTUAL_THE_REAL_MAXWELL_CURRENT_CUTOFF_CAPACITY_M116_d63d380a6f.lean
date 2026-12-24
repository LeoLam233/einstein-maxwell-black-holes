import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_DIVERGENCE_FREE_FIELD_TESTED_BY_A_COMPACT_SQUARE_OVER_ITS_OWN_POSITIVE_HARMONIC_HEIGHT_HAS_THE_TRUE_NATIVE_WEIGHTED_ENERGY_IDENTITY_M115
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic
open scoped Topology BigOperators ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem kn_actual_one_true_native_current_whose_written_spatial_rows_are_the_original_metric_gradient_performs_the_genuine_inverse_pair_on_every_test
    {Y:Type*} [TopologicalSpace Y] (A:ActualSpatialMetricAtlas Y) (W:RestActualSpatialDivergenceField A)
    (w:Y→ℝ) (grad:∀x i,W.vector x (A.chart x x) i=
      ∑j:Ix3,(A.metric x (A.chart x x))⁻¹ i j*restMassActualAtlasCotangent A w x j)
    (f:Y→ℝ) (x:Y):
    W.pairing f x=restMassNativeLapseInversePair (A.metric x (A.chart x x))⁻¹
        (restMassActualAtlasCotangent A f x) (restMassActualAtlasCotangent A w x):=by
  let e:=A.chart x
  let z:=e x
  let a:=f ∘ e.symm
  let V:=W.vector x z
  change fderiv ℝ a z V=_
  have X:=congrArg (fderiv ℝ a z) (sum_smul_endUnitAxis V)
  simp only [map_sum,map_smul,smul_eq_mul] at X
  rw [←X]
  unfold restMassNativeLapseInversePair
  apply Finset.sum_congr rfl
  intro i _
  change W.vector x (A.chart x x) i*restMassActualAtlasCotangent A f x i=_
  rw [grad x i,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _=>by ring)

theorem kn_actual_one_real_native_chart_smooth_scalar_is_globally_continuous_in_the_original_topology
    {Y:Type*} [TopologicalSpace Y] (A:ActualSpatialMetricAtlas Y) (f:Y→ℝ)
    (fs:restActualSpatialWrittenSmooth A f):Continuous f:=by
  rw [continuous_iff_continuousAt]
  intro x
  let e:=A.chart x
  have hx:=A.memSource x
  have ht:=e.map_source hx
  have fz:=((fs x).continuousOn.continuousAt (e.open_target.mem_nhds ht)).comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hx))
  apply fz.congr
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f (e.left_inv hy)

theorem kn_actual_one_true_divergence_free_Maxwell_gradient_on_the_original_harmonic_section_pays_its_entire_logarithmic_cutoff_energy_by_four_times_the_true_physical_cutoff_capacity
    {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [T2Space Y]
    [SecondCountableTopology Y] [NormalSpace Y] [SigmaCompactSpace Y] [LocallyCompactSpace Y]
    [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A:ActualSpatialMetricAtlas Y) (W:RestActualSpatialDivergenceField A)
    (compatible:∀φ:Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (w χ:Y→ℝ) (ws:restActualSpatialWrittenSmooth A w) (cs:restActualSpatialWrittenSmooth A χ)
    (wp:∀x,0<w x) (ck:HasCompactSupport χ) (hd:∀x,W.divergence x=0)
    (grad:∀x i,W.vector x (A.chart x x) i=
      ∑j:Ix3,(A.metric x (A.chart x x))⁻¹ i j*restMassActualAtlasCotangent A w x j)
    (sym:∀x i j,(A.metric x (A.chart x x))⁻¹ i j=(A.metric x (A.chart x x))⁻¹ j i)
    (pos:∀x (v:Ix3→ℝ),0≤spinPhysicalQuadratic (A.metric x (A.chart x x))⁻¹ v)
    (ci:Integrable (restMassActualAtlasCotangentNormSq A χ) A.volume):
    (∫ x,(χ x/w x)^2*W.pairing w x ∂A.volume)≤
      4*(∫ x,restMassActualAtlasCotangentNormSq A χ x ∂A.volume):=by
  let _:IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  let E:Y→ℝ:=fun x=>(χ x/w x)^2*W.pairing w x
  let L:Y→ℝ:=fun x=>2*(χ x/w x)*W.pairing χ x
  let V:=restMassActualAtlasCotangentNormSq A χ
  have cw:Continuous w:=kn_actual_one_real_native_chart_smooth_scalar_is_globally_continuous_in_the_original_topology A w ws
  have cc:Continuous χ:=kn_actual_one_real_native_chart_smooth_scalar_is_globally_continuous_in_the_original_topology A χ cs
  have ratio:Continuous (fun x=>χ x/w x):=cc.div cw (fun x=>(wp x).ne')
  have EK:HasCompactSupport E:=by
    apply ck.of_isClosed_subset (isClosed_tsupport E)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (by simp [E,image_eq_zero_of_notMem_tsupport h])
  have LK:HasCompactSupport L:=by
    apply ck.of_isClosed_subset (isClosed_tsupport L)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (by simp [L,image_eq_zero_of_notMem_tsupport h])
  have EI:Integrable E A.volume:=((ratio.pow 2).mul (W.pairing_continuous w ws)).integrable_of_hasCompactSupport EK
  have LI:Integrable L A.volume:=((continuous_const.mul ratio).mul (W.pairing_continuous χ cs)).integrable_of_hasCompactSupport LK
  have st:(∫ x,L x-E x ∂A.volume)=0:=kn_actual_the_genuine_global_native_divergence_zero_test_with_one_physical_compact_square_over_its_positive_harmonic_height_gives_the_weighted_ground_state_identity A W compatible w χ ws cs wp ck hd
  have LE : (∫ x,L x ∂A.volume)=(∫ x,E x ∂A.volume):=by
    rw [integral_sub LI EI] at st
    linarith only [st]
  have point (x:Y):L x≤(1/2:ℝ)*E x+2*V x:=by
    let B:Matrix Ix3 Ix3 ℝ:=(A.metric x (A.chart x x))⁻¹
    let a:=restMassActualAtlasCotangent A w x
    let b:=restMassActualAtlasCotangent A χ x
    let r:=χ x/w x
    have ew:W.pairing w x=spinPhysicalQuadratic B a:=
      kn_actual_one_true_native_current_whose_written_spatial_rows_are_the_original_metric_gradient_performs_the_genuine_inverse_pair_on_every_test A W w grad w x
    have ec:W.pairing χ x=restMassNativeLapseInversePair B a b:=by
      exact (kn_actual_one_true_native_current_whose_written_spatial_rows_are_the_original_metric_gradient_performs_the_genuine_inverse_pair_on_every_test A W w grad χ x).trans
        (rest_mass_actual_inverse_pair_symm B (sym x) b a)
    have T:=rest_mass_actual_inverse_pair_caccioppoli_pointwise B (sym x) (pos x) a b r 1
    simp only [mul_one,one_pow] at T
    change 2*r*W.pairing χ x≤(1/2:ℝ)*(r^2*W.pairing w x)+2*spinPhysicalQuadratic B b
    rw [ew,ec]
    linarith only [T,le_abs_self (r*restMassNativeLapseInversePair B a b)]
  have J:=integral_mono LI ((EI.const_mul (1/2:ℝ)).add (ci.const_mul 2)) point
  change (∫x,L x ∂A.volume)≤(∫x,(1/2:ℝ)*E x+2*V x ∂A.volume) at J
  rw [integral_add (EI.const_mul _) (ci.const_mul _),integral_const_mul,integral_const_mul,LE] at J
  change (∫x,E x ∂A.volume)≤4*(∫x,V x ∂A.volume)
  linarith only [J]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_true_divergence_free_Maxwell_gradient_on_the_original_harmonic_section_pays_its_entire_logarithmic_cutoff_energy_by_four_times_the_true_physical_cutoff_capacity
