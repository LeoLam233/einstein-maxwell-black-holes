import integration_tod3.RestActualFiniteInnerCutoffProduct
import integration_tod3.RestActualAtlasLapseCaccioppoliPair

/-! The actual squared cutoff gradient in the original atlas
is a continuous scalar. On a real compact collar band its
weighted price is integrable; this need not be supplied as an
additional premise to the same original lapse argument. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_actual_cutoff_cotangent_norm_continuous
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y)
    (φ : Y→ℝ) (φs : restActualSpatialWrittenSmooth A φ) (φ0 : ∀ x,0≤φ x) :
    Continuous (restMassActualAtlasCotangentNormSq A φ) := by
  let N := fun x=>1+φ x
  let Q := fun _ : Y=>(0:ℝ)
  let E := restMassActualAtlasLapseEnergy A N Q
  have Ns : restActualSpatialWrittenSmooth A N := fun p=>
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(1:ℝ)) (A.chart p).target).add (φs p)
  have N0 (x : Y) : 0<N x := by unfold N; linarith only [φ0 x]
  have exactAt (x : Y) : E x=restMassActualAtlasCotangentNormSq A φ x := by
    have A' := rest_mass_actual_atlas_lapse_energy_native_cutoff_book A N Q Ns N0 x
    change E x=restMassActualAtlasCotangentNormSq A N x+(N x)^2*0 at A'
    rw [mul_zero,add_zero] at A'
    rw [A']
    have dx := (A.chart x).map_source (A.memSource x)
    have H : DifferentiableAt ℝ (φ ∘ (A.chart x).symm) (A.chart x x) :=
      (((φs x) _ dx).contDiffAt ((A.chart x).open_target.mem_nhds dx)).differentiableAt (by simp)
    have J (i : Ix3) : restMassActualAtlasCotangent A N x i=restMassActualAtlasCotangent A φ x i := by
      unfold restMassActualAtlasCotangent normCutSpatialPartial
      have T := (H.hasFDerivAt.const_add 1).fderiv
      change fderiv ℝ (fun y=>1+φ ((A.chart x).symm y)) (A.chart x x)=_ at T
      exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) T
    unfold restMassActualAtlasCotangentNormSq
    rw [funext J]
  rw [←funext exactAt,continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  let v := N ∘ e.symm
  let Z := restMassNativeLapseEnergy (A.metric x) v (Q ∘ e.symm)
  have xS := A.memSource x
  have zT := e.map_source xS
  have dv := (Ns x).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞)
  have hGrad (i : Ix3) : ContDiffOn ℝ ∞
      (fun y=>restMassNativeGradient (A.metric x) v y i) e.target := by
    have h (j : Ix3) := actualMatrix_inverse_coefficient_contDiffOn e.target (A.metric x) (A.metricSmooth x)
      (fun y hy=>(A.metricPositive x y hy).ne') i j
    unfold restMassNativeGradient
    exact ContDiffOn.sum (fun j _=>(h j).mul (dv.clm_apply contDiffOn_const))
  have C : ContinuousOn Z e.target := by
    have H : ContDiffOn ℝ ∞ (fun y=>∑ i : Ix3,normCutSpatialPartial v y i*
        restMassNativeGradient (A.metric x) v y i) e.target :=
      ContDiffOn.sum (fun i _=>(dv.clm_apply contDiffOn_const).mul (hGrad i))
    exact H.continuousOn.add (((Ns x).continuousOn.pow 2).mul continuousOn_const)
  have P := (C.continuousAt (e.open_target.mem_nhds zT)).comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds xS))
  apply P.congr
  filter_upwards [e.open_source.mem_nhds xS] with y hy
  exact (rest_mass_actual_atlas_lapse_energy_reads_native A N Q Ns x y hy (N0 y)).symm

theorem rest_mass_actual_weighted_cutoff_normSq_integrable_of_compact_band
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y] [Nonempty Y]
    (A : ActualSpatialMetricAtlas Y) (N φ : Y→ℝ)
    (Nc : Continuous N) (φs : restActualSpatialWrittenSmooth A φ) (φ0 : ∀ x,0≤φ x)
    (K : Set Y) (Kc : IsCompact K)
    (outside : ∀ x∉K,∃ c : ℝ,φ=ᶠ[𝓝 x](fun _=>c)) :
    Integrable (fun x=>(N x)^2*restMassActualAtlasCotangentNormSq A φ x) A.volume := by
  let W := fun x=>(N x)^2*restMassActualAtlasCotangentNormSq A φ x
  have Wc : Continuous W := (Nc.pow 2).mul (rest_mass_actual_cutoff_cotangent_norm_continuous A φ φs φ0)
  have support : HasCompactSupport W := by
    apply Kc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Kc.isClosed
    intro x hx
    by_contra notK
    obtain ⟨c,C⟩ := outside x notK
    let e := A.chart x
    have e0 := A.memSource x
    have D : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have d := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source e0))).tendsto
      rwa [e.left_inv e0] at d
    have Z : φ ∘ e.symm=ᶠ[𝓝 (e x)](fun _=>c) := C.comp_tendsto D
    have H : restMassActualAtlasCotangent A φ x=0 := by
      funext i
      unfold restMassActualAtlasCotangent normCutSpatialPartial
      have k : fderiv ℝ (fun _ : SpaceModel=>c) (e x)=0 := (hasFDerivAt_const c (e x)).fderiv
      rw [Z.fderiv_eq,k,_root_.zero_apply,Pi.zero_apply]
    apply hx
    unfold W restMassActualAtlasCotangentNormSq
    rw [H]
    simp [spinPhysicalQuadratic]
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  exact Wc.integrable_of_hasCompactSupport support

#print axioms rest_mass_actual_cutoff_cotangent_norm_continuous
#print axioms rest_mass_actual_weighted_cutoff_normSq_integrable_of_compact_band
end
end EMClassification.Tod3.RestHarmonic
