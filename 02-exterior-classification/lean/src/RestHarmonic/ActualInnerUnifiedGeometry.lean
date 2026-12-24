import integration_tod3.RestActualInnerFiniteTrueVolume
import integration_tod3.RestActualLapseAllEndTraces

/-! Finite physical angular-cover charts and one positive physical metric
produce the exact inner cutoff receipts. The two permitted geometric
mechanisms give a common implementation, not two separately selected
lapse currents or an extra vanishing normal-derivative assumption. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Nonempty Y] [SecondCountableTopology Y] {A : ActualSpatialMetricAtlas Y}

structure RestMassActualCompactFaceGeometry
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) where
  rho : Y→ℝ
  rhoRead : ∀ x∈P.U,rho x=Real.exp (-P.σ x)
  gradBound : ℝ
  gradBound_nonneg : 0≤gradBound
  grad : ∀ x∈P.U,restMassActualAtlasCotangentNormSq A rho x≤gradBound
  lapseBound : ℝ
  lapse : ∀ x∈P.U,|N x|≤lapseBound*rho x
  count : ℕ
  pieces : ℕ→Fin count→Set Y
  cover : ∀ n,P.nativeWideBand n⊆⋃ j,pieces n j
  chart : ∀ n j,RestMassActualPhysicalVolumeSlab A (pieces n j) 0
    (Real.exp (-(P.base+(n:ℝ)-1)))
  volumeBound : Fin count→ℝ
  uniformAngular : ∀ n j,(chart n j).angularPrice≤volumeBound j

structure RestMassActualCylindricalGeometry
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) where
  trace : P.UniformZeroLapse N
  gradBound : ℝ
  gradBound_nonneg : 0≤gradBound
  grad : ∀ x∈P.U,restMassActualAtlasCotangentNormSq A P.σ x≤gradBound
  count : ℕ
  pieces : ℕ→Fin count→Set Y
  cover : ∀ n,P.nativeWideBand n⊆⋃ j,pieces n j
  chart : ∀ n j,RestMassActualPhysicalVolumeSlab A (pieces n j)
    (P.base+(n:ℝ)-1) (P.base+(n:ℝ)+2)
  volumeBound : Fin count→ℝ
  uniformAngular : ∀ n j,(chart n j).angularPrice≤volumeBound j

def RestMassActualInnerPhysicalGeometry
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) : Type _ :=
  RestMassActualCompactFaceGeometry P N ⊕ RestMassActualCylindricalGeometry P N

variable [T2Space Y] [LocallyCompactSpace Y]

theorem rest_mass_actual_physical_inner_geometry_supplies_lapse_and_cutoffs
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) (Nc : Continuous N)
    (hA : RestMassAtlasMetricPositive A) (G : RestMassActualInnerPhysicalGeometry P N) :
    P.UniformZeroLapse N ∧
    ∀ φ : ℕ→Y→ℝ,(∀ n,φ n∈({P.exhaustionCut n,P.bandCompanion n} : Set (Y→ℝ)))→
      (∀ n,Integrable (restMassActualNativeCutoffEnergy A N (φ n)) A.volume) ∧
      Tendsto (fun n=>∫ x,restMassActualNativeCutoffEnergy A N (φ n) x ∂A.volume) atTop (𝓝 0) := by
  rcases G with G|G
  · have V := P.actual_face_wide_volume_goes_to_zero G.pieces G.cover G.chart G.volumeBound G.uniformAngular
    exact ⟨P.actual_face_linear_lapse_has_uniform_zero_trace N G.rho G.lapseBound G.rhoRead G.lapse,
      P.actual_compact_face_cutoff_energies hA N G.rho Nc G.rhoRead G.gradBound G.lapseBound
        G.gradBound_nonneg G.lapse G.grad V⟩
  · obtain ⟨δ,δlim,price⟩ := P.actual_zero_lapse_has_uniform_wide_band_sequence N Nc G.trace
    let V := 3*(∑ j,G.volumeBound j)
    have Vread := P.actual_cylinder_wide_volume_stays_bounded G.pieces G.cover G.chart G.volumeBound G.uniformAngular
    have V0 : 0≤V := ENNReal.toReal_nonneg.trans (Vread 0)
    exact ⟨G.trace,P.actual_cylinder_cutoff_energies hA N Nc δ δlim G.gradBound V
      G.gradBound_nonneg V0 (fun n x hx=>(price n).2 x hx) (fun n x hx=>G.grad x hx.1) Vread⟩

#print axioms rest_mass_actual_physical_inner_geometry_supplies_lapse_and_cutoffs
end
end EMClassification.Tod3.RestHarmonic
