import TOD4_GRAPH_ACTUAL_OUTER_SIGNED_PRESSURE_READS_PHYSICAL_FLUX_R3
import TOD4_GRAPH_ACTUAL_OUTER_PRESSURE_SECANT_UNIFORM_R6

open Set Filter Function Matrix
open scoped BigOperators
namespace EMClassification.Tod4
noncomputable section

theorem actualOuter_admissible_slope_controls_original_weak_flux
    (G : Cov2) (x : SpaceTimeModel) (D : SpaceModel→L[ℝ]ℝ)
    (neg : (G x).det<0) (sym : ((G x)⁻¹).transpose=(G x)⁻¹)
    (A J b m₀ : ℝ) (m₀0 : 0<m₀) (b0 : 0<b) (J0 : 0≤J) :
    let q := (G x)⁻¹
    let p := horizonWrittenDualVector D
    let a := -q 0 0
    let c := -(∑ i : Ix3,q i.succ 0*p i)
    let n := ∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*p i*p j
    let M := max 1 ((A+2*J)/b)
    let C := A+2*J*M
    m₀≤Real.sqrt (-(G x).det)→0<a→a≤A→|c|≤J*‖p‖→b*‖p‖^2≤n→
    0<stationaryGraphPressure G (actualOuterSlopeChord p 1) x→
      ‖D‖≤M ∧ (∀ s∈Icc (0:ℝ) 1,0<stationaryGraphPressure G (actualOuterSlopeChord p s) x ∧
        stationaryGraphPressure G (actualOuterSlopeChord p s) x≤C) ∧
      (m₀/Real.sqrt C)*b*‖D‖^2≤
        actualOuterPhysicalFluxPair G x p p 1-actualOuterPhysicalFluxPair G x p p 0 := by
  intro q p a c n M C MD a0 aU CD ND P0
  have H (s : ℝ) := actualOuter_chord_pressure_and_pair_read_same_physical_flux G x p neg sym s
  have P : 0<a-2*c-n := by
    rw [(H 1).1] at P0
    simpa only [one_pow,mul_one] using P0
  have same : ‖p‖=‖D‖ := horizon_written_dual_vector_norm D
  obtain ⟨R,B,U⟩ := actualOuter_physical_signed_pressure_secant_has_uniform_coercivity
    (Real.sqrt (-(G x).det)) a c n ‖p‖ A J b m₀ m₀0 MD a0 aU J0 b0 (norm_nonneg _) CD ND P
  refine ⟨same ▸ R,?_ ,?_⟩
  · intro s S
    rw [(H s).1]
    exact B s S
  · rw [(H 1).2,(H 0).2,←same]
    exact U

theorem actualOuter_static_band_original_no_negative_signed_flux
    (G : Cov2) (x : SpaceTimeModel) (p : SpaceModel)
    (neg : (G x).det<0) (sym : ((G x)⁻¹).transpose=(G x)⁻¹)
    (zero : ∀ i : Ix3,((G x)⁻¹) i.succ 0=0)
    (pos : 0≤∑ i : Ix3,∑ j : Ix3,((G x)⁻¹) i.succ j.succ*p i*p j) :
    actualOuterPhysicalFluxPair G x p p 0=0 ∧
    0≤actualOuterPhysicalFluxPair G x p p 1 := by
  let q := (G x)⁻¹
  let C := -(∑ i : Ix3,q i.succ 0*p i)
  have C0 : C=0 := by simp [C,q,zero]
  have H (s : ℝ) := (actualOuter_chord_pressure_and_pair_read_same_physical_flux G x p neg sym s).2
  refine ⟨?_,?_⟩
  · rw [H 0]
    change graphFluxRay _ _ C _ 0=0
    rw [C0]
    simp [graphFluxRay]
  · rw [H 1]
    change 0≤graphFluxRay _ _ C (∑ i : Ix3,∑ j : Ix3,q i.succ j.succ*p i*p j) 1
    rw [C0]
    unfold graphFluxRay
    positivity

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_admissible_slope_controls_original_weak_flux
#print axioms EMClassification.Tod4.actualOuter_static_band_original_no_negative_signed_flux
