import integration_tod3.RestActualMassPositiveAtlas
import integration_tod3.RestActualConnectedLapseRigidity

/-! Consequences of the original same-graph lapse energy. Both
cases retain the actual lapse and the actual scalar force: no-inner
energy zero fixes N=1 and eliminates Q; unequal true end traces
give strict positivity (before any parameter normalization). -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def RestMassAtlasMetricPositive {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) : Prop :=
  ∀ p y,y∈(A.chart p).target→∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (A.metric p y) u

theorem rest_mass_atlas_lapse_energy_nonnegative
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (N Q : M→ℝ) (Ns : restActualSpatialWrittenSmooth A N) (Np : ∀ x,0<N x)
    (Q0 : ∀ x,0≤Q x) (H : RestMassAtlasMetricPositive A) :
    ∀ x,0≤restMassActualAtlasLapseEnergy A N Q x := by
  intro x
  let e := A.chart x
  let z := e x
  have xs := A.memSource x
  have zT := e.map_source xs
  rw [rest_mass_actual_atlas_lapse_energy_reads_native A N Q Ns x x xs (Np x)]
  apply rest_actual_original_lapse_energy_nonnegative
  · intro u
    by_cases h : u=0
    · rw [h]
      simp [spinPhysicalQuadratic]
    · exact (rest_mass_actual_inverse_positive_of_same_spatial_metric (A.metric x z)
        (isUnit_iff_ne_zero.mpr (A.metricPositive x z zT).ne') (H x z zT) u h).le
  · exact Q0 (e.symm z)

theorem rest_mass_atlas_zero_integral_is_same_lapse_one_and_force_zero
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (N Q : M→ℝ)
    (Ns : restActualSpatialWrittenSmooth A N) (Np : ∀ x,0<N x)
    (Q0 : ∀ x,0≤Q x) (H : RestMassAtlasMetricPositive A)
    (Ec : Continuous (restMassActualAtlasLapseEnergy A N Q))
    (EI : Integrable (restMassActualAtlasLapseEnergy A N Q) A.volume)
    (Z : (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=0)
    (outer : ℕ→M) (Lout : Tendsto (fun n=>N (outer n)) atTop (𝓝 1)) :
    (∀ x,N x=1) ∧ ∀ x,Q x=0 := by
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  have E0 := rest_mass_atlas_lapse_energy_nonnegative A N Q Ns Np Q0 H
  have energy := rest_mass_actual_zero_continuous_energy_is_zero_everywhere A.volume _ Ec E0 EI Z
  have slots (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) :
      normCutSpatialPartial (N ∘ (A.chart p).symm) y=0 ∧ Q ((A.chart p).symm y)=0 := by
    let e := A.chart p
    let x := e.symm y
    have xs := e.map_target hy
    have E := rest_mass_actual_atlas_lapse_energy_reads_native A N Q Ns p x xs (Np x)
    change restMassActualAtlasLapseEnergy A N Q x=
      restMassNativeLapseEnergy (A.metric p) (N ∘ e.symm) (Q ∘ e.symm) (e x) at E
    rw [energy x,e.right_inv hy] at E
    exact rest_mass_original_lapse_zero_energy_removes_gradient_and_Jacobi _ _ _ _
      (rest_mass_actual_inverse_positive_of_same_spatial_metric (A.metric p y)
        (isUnit_iff_ne_zero.mpr (A.metricPositive p y hy).ne') (H p y hy))
      (Np x) (Q0 x) E.symm
  refine ⟨rest_mass_actual_lapse_zero_gradient_and_same_outer_limit A N Ns
    (fun p y hy=>(slots p y hy).1) outer Lout,?_⟩
  intro x
  have E := (slots x (A.chart x x) ((A.chart x).map_source (A.memSource x))).2
  rwa [(A.chart x).left_inv (A.memSource x)] at E

theorem rest_mass_atlas_unequal_actual_end_lapse_forces_positive_same_mass
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M]
    (A : ActualSpatialMetricAtlas M) (N Q : M→ℝ)
    (Ns : restActualSpatialWrittenSmooth A N) (Np : ∀ x,0<N x)
    (Q0 : ∀ x,0≤Q x) (H : RestMassAtlasMetricPositive A)
    (Ec : Continuous (restMassActualAtlasLapseEnergy A N Q))
    (EI : Integrable (restMassActualAtlasLapseEnergy A N Q) A.volume)
    (m : ℝ) (Mass : (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=4*Real.pi*m)
    (outer inner : ℕ→M) (Lout : Tendsto (fun n=>N (outer n)) atTop (𝓝 1))
    (Lin : Tendsto (fun n=>N (inner n)) atTop (𝓝 0)) : 0<m := by
  have M0 : 0≤4*Real.pi*m :=
    Mass ▸ integral_nonneg (rest_mass_atlas_lapse_energy_nonnegative A N Q Ns Np Q0 H)
  have m0 : 0≤m := nonneg_of_mul_nonneg_right M0 (by positivity)
  by_contra no
  have mz : m=0 := le_antisymm (le_of_not_gt no) m0
  have Z : (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=0 := by rw [Mass,mz,mul_zero]
  have O := (rest_mass_atlas_zero_integral_is_same_lapse_one_and_force_zero A N Q Ns Np Q0 H
    Ec EI Z outer Lout).1
  have t : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 0) := Lin.congr (fun n=>O (inner n))
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x:=(1:ℝ))) t)

#print axioms rest_mass_atlas_lapse_energy_nonnegative
#print axioms rest_mass_atlas_zero_integral_is_same_lapse_one_and_force_zero
#print axioms rest_mass_atlas_unequal_actual_end_lapse_forces_positive_same_mass
end
end EMClassification.Tod3.RestHarmonic
