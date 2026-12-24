import integration_tod3.RestActualNoInnerKomarTailOnly
import integration_tod3.RestActualAtlasSameOuterFlux
import integration_tod3.RestActualOriginalLapseOuterTrace
import integration_tod3.RestActualAtlasMassRigidity
import integration_tod3.RestActualNoInnerSameKomarMassZero

/-! The simultaneous C30R no-inner-end Komar and lapse steps.
They concern the same ADM coefficient, metric atlas, and original
maximal graph on the actual selected end. Komar agreement is required only on the actual far tail. No mass, far lapse
normalization, or global lapse energy is independently assigned. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false

theorem rest_mass_original_no_inner_harmonic_tail_same_graph_zero_mass_and_lapse_rigidity
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y] [ChartedSpace SpaceModel Y]
    [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (B : RestActualSpatialClosedOrientedTwo A) (p : Y)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (chartInverse : ∀ q,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart q).symm (A.chart q).target)
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (endChart : restActualExteriorOpen S⊆(A.chart p).target)
    (tailClosed : ∀ r>S,IsClosed {x : Y | x∈(A.chart p).source∧r≤‖A.chart p x‖})
    (noInner : ∀ r>S,IsCompact {x : Y | ¬ (x∈(A.chart p).source∧r<‖A.chart p x‖)})
    (sameKomar : let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
      ∀ y∈restActualExteriorOpen S,B.sign p y=C.orientation ∧
        ∀ i j : Ix3,B.form p y i j=H (restTimeWrittenSlice τ y) i.succ j.succ)
    (N Q : Y→ℝ) (Ns : restActualSpatialWrittenSmooth A N) (Qc : Continuous Q)
    (N0 : ∀ x,0<N x) (Q0 : ∀ x,0≤Q x)
    (hSym : ∀ p' y,y∈(A.chart p').target→(A.metric p' y).transpose=A.metric p' y)
    (hPos : RestMassAtlasMetricPositive A)
    (jacobi : ∀ p' y,y∈(A.chart p').target→ restMassNativeLapseLaplacian
      (A.metric p') (N ∘ (A.chart p').symm) y=Q ((A.chart p').symm y)*N ((A.chart p').symm y))
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (sameH : ∀ y∈restActualExteriorOpen W.R,A.metric p y=W.h y)
    (sameN : ∀ y∈restActualExteriorOpen W.R,N ((A.chart p).symm y)=W.N y)
    (n : GraphUnitSphere) :
    M=0 ∧ (∀ x,N x=1) ∧ (∀ x,Q x=0) := by
  have M0 := rest_mass_no_inner_true_Komar_tail_agreement_forces_same_ADM_zero L tail M adm A B p smooth
    chartInverse S endChart tailClosed noInner sameKomar
  let V₀ := restMassActualAtlasPhysicalLapseDivergence A N Q Ns Qc N0 hSym jacobi
  let J := restMassWrittenAtlasDensityCurrent A N p
  let R := max S W.R
  have native (y : SpaceModel) (_ : y∈(A.chart p).target) (i : Ix3) :
      J i y=actualHorizontalChartDensity (A.metric p) y*V₀.vector p y i := rfl
  have Jc (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen R) := by
    have sub : restActualExteriorOpen R⊆restActualExteriorOpen W.R :=
      fun y hy=>(le_max_right S W.R).trans_lt hy
    exact ((rest_mass_one_true_graph_current_continuous_at_spatial_end W i).mono sub).congr
      (fun y hy=>rest_mass_atlas_current_reads_same_actual_written_lapse A N p W.h W.N W.R
        sameH sameN y (sub hy) i)
  have F := rest_mass_lapse_atlas_outer_flux_is_fourPi_same_original_ADM A N p L tail M adm W sameH sameN
  have E0 : ∀ x,0≤V₀.divergence x := rest_mass_atlas_lapse_energy_nonnegative A N Q Ns N0 Q0 hPos
  have E := rest_mass_actual_no_inner_outer_exhaustions_produce_full_energy V₀ E0 p smooth
    (rest_actual_native_global_cutoffs_compatible A chartInverse) R (4*Real.pi*M) J Jc
    (fun y hy=>endChart ((le_max_left S W.R).trans_lt hy))
    (fun a ha=>tailClosed a ((le_max_left S W.R).trans_lt ha))
    (fun b hb=>noInner b ((le_max_left S W.R).trans_lt hb)) native F
  have Z : (∫ x,restMassActualAtlasLapseEnergy A N Q x ∂A.volume)=0 := by
    change (∫ x,V₀.divergence x ∂A.volume)=0
    rw [E.2,M0,mul_zero]
  obtain ⟨outer,LO⟩ := rest_mass_lapse_atlas_has_true_outer_sequence_limit A N p L tail M adm W N0 sameN n
  exact ⟨M0,rest_mass_atlas_zero_integral_is_same_lapse_one_and_force_zero A N Q Ns N0 Q0 hPos
    V₀.divContinuous E.1 Z outer LO⟩

#print axioms rest_mass_original_no_inner_harmonic_tail_same_graph_zero_mass_and_lapse_rigidity
end
end EMClassification.Tod3.RestHarmonic
