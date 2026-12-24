import integration_tod3.RestActualInnerLapseTrueCaccioppoliSequence
import integration_tod3.RestActualMassFiniteEndsStokes
import integration_tod3.RestActualAtlasMassRigidity
import integration_tod3.RestActualLapseStrictGlobal

/-! Actual original-graph mass and denominator opening with
physical outer and inner collars. Every end input is evaluated on
the same lapse current from the original Einstein--Maxwell atlas.
The signed inner limit is derived from the measured cutoff prices. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_actual_original_atlas_metric_positive_produced
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (C : ∀ x,RestMassActualAtlasFoliationChart A N Q x) :
    RestMassAtlasMetricPositive A := by
  intro p x hx u u0
  let h := A.metric p x
  have h0 : IsUnit h.det := isUnit_iff_ne_zero.mpr (A.metricPositive p x hx).ne'
  have E := Matrix.mul_nonsing_inv h h0
  have H : IsUnit h⁻¹.det := by
    have J := congrArg Matrix.det E
    rw [Matrix.det_mul,Matrix.det_one] at J
    apply isUnit_iff_ne_zero.mpr
    intro Z
    rw [Z,mul_zero] at J
    exact zero_ne_one J
  have Eq : (h⁻¹)⁻¹=h := Matrix.inv_eq_left_inv E
  change 0<spinPhysicalQuadratic h u
  rw [←Eq]
  exact rest_mass_actual_inverse_positive_of_same_spatial_metric h⁻¹ H
    ((C p).actual_inverse_elliptic x hx).2 u u0

theorem rest_mass_actual_initial_original_graph_finite_ends_energy_and_positive_ADM_mass
    {Y I : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [T2Space Y] [SecondCountableTopology Y]
    [NormalSpace Y] [SigmaCompactSpace Y] [LocallyCompactSpace Y]
    [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (compatible : ∀ φ : Y→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (s : Finset I) (out : I) (outS : out∈s)
    (u : ℕ→I→Y→ℝ) (K : ℕ→I→Set Y)
    (closed : ∀ n i,i∈s→IsClosed (K n i))
    (disj : ∀ n i,i∈s→∀ j∈s,i≠j→Disjoint (K n i) (K n j))
    (offCore : ∀ n i,i∈s→∀ x∉K n i,u n i x=1)
    (u0 : ∀ n i x,0≤u n i x) (u1 : ∀ n i x,u n i x≤1)
    (uMono : ∀ n k,n≤k→∀ i x,u n i x≤u k i x)
    (cover : ∀ i∈s,∀ x,∃ n,u n i x=1)
    (smooth : ∀ n,restActualSpatialWrittenSmooth A (fun x=>∏ i∈s,u n i x))
    (compact : ∀ n,HasCompactSupport (fun x=>∏ i∈s,u n i x))
    (mass : ℝ) (f : ℕ→ℝ) (fLim : Tendsto f atTop (𝓝 (4*Real.pi*mass)))
    (outer inner : ℕ→Y) (outerTrace : Tendsto (fun n=>N (outer n)) atTop (𝓝 1))
    (innerTrace : Tendsto (fun n=>N (inner n)) atTop (𝓝 0))
    (superlevels : ∀ q,1<q→IsCompact {y | q≤N y})
    (η : I→ℕ→Y→ℝ)
    (ηs : ∀ i∈s,i≠out→∀ n,restActualSpatialWrittenSmooth A (η i n))
    (ηK : ∀ i∈s,i≠out→∀ n,HasCompactSupport (fun x=>η i n x*η i n x))
    (matchCut : ∀ i∈s,i≠out→∀ n x,η i n x=1 ∨ restMassActualAtlasCotangent A (u n i) x=0) :
    let D := restMassActualOriginalLapseJacobiDivergence A N Q C hDim
    let V := fun i n x=>(N x)^2*restMassActualAtlasCotangentNormSq A (η i n) x
    let W := fun i n x=>(N x)^2*restMassActualAtlasCotangentNormSq A (u n i) x
    (∀ n i,i∈s→Integrable (D.pairing (u n i)) A.volume)→
    (∀ n,(∫ x,D.pairing (u n out) x ∂A.volume)= -f n)→
    (∀ i∈s,i≠out→∀ n,Integrable (V i n) A.volume ∧ Integrable (W i n) A.volume)→
    (∀ i∈s,i≠out→(Tendsto (fun n=>∫ x,V i n x ∂A.volume) atTop (𝓝 0)) ∧
      (Tendsto (fun n=>∫ x,W i n x ∂A.volume) atTop (𝓝 0)))→
    Integrable (restMassActualAtlasLapseEnergy A N Q) A.volume ∧
      (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=4*Real.pi*mass ∧
      0<mass ∧ ∀ x,0<N x ∧ N x<1 := by
  intro D V W pairs outRead budgets limits
  let J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q C hDim
  have hP := rest_mass_actual_original_atlas_metric_positive_produced A N Q C
  have E0 : ∀ x,0≤D.divergence x := rest_mass_atlas_lapse_energy_nonnegative A N Q J.1 J.2.1 J.2.2.1 hP
  have innerLimit (i : I) (hi : i∈s) (ho : i≠out) :
      Tendsto (fun n=>∫ x,D.pairing (u n i) x ∂A.volume) atTop (𝓝 0) :=
    rest_mass_actual_inner_end_pairing_vanishes_from_true_cutoff_prices A N Q C hDim compatible
      (η i) (fun n=>u n i) (ηs i hi ho) (ηK i hi ho) (matchCut i hi ho)
      (fun n=>(budgets i hi ho n).1) (fun n=>(budgets i hi ho n).2)
      (fun n=>pairs n i hi) (limits i hi ho).1 (limits i hi ho).2
  have ⟨Int,Mass⟩ := rest_mass_actual_finite_ends_full_energy_from_true_cutoff_stokes D E0 compatible
    s out outS u K closed disj offCore u0 u1 uMono cover smooth compact pairs f (4*Real.pi*mass)
    outRead fLim innerLimit
  have strict := rest_mass_atlas_unequal_actual_end_lapse_forces_positive_same_mass
    A N Q J.1 J.2.1 J.2.2.1 hP D.divContinuous Int mass Mass outer inner outerTrace innerTrace
  exact ⟨Int,Mass,strict,rest_mass_actual_original_positive_lapse_strictly_below_one A N Q C hDim
    superlevels outer inner outerTrace innerTrace⟩

#print axioms rest_mass_actual_original_atlas_metric_positive_produced
#print axioms rest_mass_actual_initial_original_graph_finite_ends_energy_and_positive_ADM_mass
end
end EMClassification.Tod3.RestHarmonic
