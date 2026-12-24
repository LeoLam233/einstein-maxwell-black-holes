import integration_tod3.RestActualAtlasLapseCaccioppoliPair

/-! Apply Caccioppoli to the actual signed end pairing of the
original graph lapse, not to a freely chosen energy or current.
The input collars specify only real compact cutoffs and the
same physical integral prices. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def restMassActualOriginalLapseJacobiDivergence
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y)
    (N Q : Y→ℝ) (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4) : RestActualSpatialDivergenceField A :=
  let J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q C hDim
  restMassActualAtlasPhysicalLapseDivergence A N Q J.1
    (rest_mass_actual_original_atlas_lapse_force_continuous A N Q C hDim) J.2.1
    (fun p x hx=>(C p).actual_induced_metric_symmetric x hx) J.2.2.2

theorem rest_mass_actual_inner_lapse_cutoff_pointwise_absorption
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y)
    (N Q : Y→ℝ) (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (η χ : Y→ℝ) (ηs : restActualSpatialWrittenSmooth A η)
    (x : Y) (matchCut : η x=1 ∨ restMassActualAtlasCotangent A χ x=0) :
    let D := restMassActualOriginalLapseJacobiDivergence A N Q C hDim
    let E := (η x)^2*D.divergence x
    let V := (N x)^2*restMassActualAtlasCotangentNormSq A η x
    let W := (N x)^2*restMassActualAtlasCotangentNormSq A χ x
    |D.pairing (fun y=>η y*η y) x|≤E/2+2*V ∧ |D.pairing χ x|≤E/2+W/2 := by
  intro D E V W
  let M := (A.metric x (A.chart x x))⁻¹
  let a := restMassActualAtlasCotangent A N x
  let b := restMassActualAtlasCotangent A η x
  let c := restMassActualAtlasCotangent A χ x
  let J := rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q C hDim
  obtain ⟨MS,MP⟩ := (C x).actual_inverse_elliptic (A.chart x x) ((A.chart x).map_source (A.memSource x))
  have M0 (v : Ix3→ℝ) : 0≤spinPhysicalQuadratic M v := by
    by_cases h : v=0
    · subst v; simp [spinPhysicalQuadratic]
    · exact (MP v h).le
  have ED : D.divergence x=spinPhysicalQuadratic M a+(N x)^2*Q x :=
    rest_mass_actual_atlas_lapse_energy_native_cutoff_book A N Q J.1 J.2.1 x
  have Ee : (η x)^2*spinPhysicalQuadratic M a≤E := by
    change (η x)^2*spinPhysicalQuadratic M a≤(η x)^2*D.divergence x
    rw [ED]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (J.2.2.1 x)))
      (sq_nonneg _)
  have E0 : 0≤E := (mul_nonneg (sq_nonneg _) (M0 a)).trans Ee
  have pairs (u : Y→ℝ) : D.pairing u x=N x*restMassNativeLapseInversePair M a
      (restMassActualAtlasCotangent A u x) := by
    have H := rest_mass_actual_atlas_lapse_pairing_same_inverse A N Q J.1
      (rest_mass_actual_original_atlas_lapse_force_continuous A N Q C hDim) J.2.1
      (fun p y hy=>(C p).actual_induced_metric_symmetric y hy) J.2.2.2 u x
    change D.pairing u x=N x*restMassNativeLapseInversePair M (restMassActualAtlasCotangent A u x) a at H
    rw [rest_mass_actual_inverse_pair_symm M MS] at H
    exact H
  constructor
  · rw [D.pairing_square_actual_written η ηs x,pairs η]
    have F : 2*η x*(N x*restMassNativeLapseInversePair M a b)=
        2*(η x*N x*restMassNativeLapseInversePair M a b) := by ring
    change |2*η x*(N x*restMassNativeLapseInversePair M a b)|≤E/2+2*V
    rw [F,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have H := rest_mass_actual_inverse_pair_caccioppoli_pointwise M MS M0 a b (η x) (N x)
    have R : 2*(N x)^2*spinPhysicalQuadratic M b=2*V := by
      change _=2*((N x)^2*spinPhysicalQuadratic M b)
      ring
    rw [R] at H
    linarith only [H,Ee]
  · rw [pairs χ]
    rcases matchCut with Eta|Chi
    · have H := rest_mass_actual_inverse_pair_young M MS M0 a c 1 (N x)
      have F := Ee
      rw [Eta,one_pow,one_mul] at F
      simp only [one_mul,one_pow] at H
      change |N x*restMassNativeLapseInversePair M a c|≤E/2+W/2
      change |N x*restMassNativeLapseInversePair M a c|≤(spinPhysicalQuadratic M a+W)/2 at H
      linarith only [H,F]
    · change |N x*restMassNativeLapseInversePair M a c|≤E/2+W/2
      have R : c=0 := Chi
      rw [R]
      have P : restMassNativeLapseInversePair M a 0=0 := by simp [restMassNativeLapseInversePair]
      rw [P,mul_zero,abs_zero]
      exact add_nonneg (by linarith only [E0])
        (by have Z := mul_nonneg (sq_nonneg (N x)) (M0 c); change 0≤W at Z; linarith only [Z])

#print axioms restMassActualOriginalLapseJacobiDivergence
#print axioms rest_mass_actual_inner_lapse_cutoff_pointwise_absorption
end
end EMClassification.Tod3.RestHarmonic
