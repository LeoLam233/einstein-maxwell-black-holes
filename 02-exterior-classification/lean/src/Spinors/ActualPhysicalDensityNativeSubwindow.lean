import integration_tod3.SpinActualNativeCompactVolumeComparison
import integration_tod3.SpinActualNativeCubeStrongMeasureRead

/-! Actual Cartesian product-Lebesgue comparison on any
measurable part of the original closed cube. In particular the
open primitive window fits the genuine open physical core without
including its faces in the original test normalization. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10700000

namespace ActualSpatialMetricAtlas
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

theorem actual_same_native_subwindow_paid_by_physical_h_density
    (A : ActualSpatialMetricAtlas M) (p : M) (a b c L : ℝ)
    (closed : actualSpaceCubeCL.symm '' actualClosedCube a b c L⊆(A.chart p).target)
    (D : Set CubePoint) (Dm : MeasurableSet D) (Dc : D⊆actualClosedCube a b c L) :
    let U := actualSpaceCubeCL ⁻¹' D
    let P := A.physicalImage p U
    ∃ B : ℝ,0<B ∧ ∀ (w : M→ℝ),Measurable w →
      (∀ x∈P,0≤w x) → IntegrableOn w P A.volume →
      IntegrableOn (fun y=>w ((A.chart p).symm (actualSpaceCubeCL.symm y))) D cubeLebesgue ∧
      (∫ y in D,w ((A.chart p).symm (actualSpaceCubeCL.symm y)) ∂cubeLebesgue)≤
        B*(∫ x in P,w x ∂A.volume) := by
  intro U P
  let e := A.chart p
  let F := nullAreaChartExtension e p
  let K := actualSpaceCubeCL.symm '' actualClosedCube a b c L
  have Kc : IsCompact K := (actual_closed_cartesian_cube_compact a b c L).image actualSpaceCubeCL.symm.continuous
  obtain ⟨d,_D,d₀,_D₀,B⟩ := A.actual_density_has_positive_compact_comparison p Kc closed

  have KU : U⊆K := fun y hy=>⟨actualSpaceCubeCL y,Dc hy,actualSpaceCubeCL.symm_apply_apply y⟩
  have Ue : U⊆e.target := KU.trans closed

  have Um : MeasurableSet U := Dm.preimage actualSpaceCubeCL.continuous.measurable
  let μ := (MeasureTheory.volume : Measure SpaceModel).restrict U
  let ν := cubeLebesgue.restrict D
  have EQ : (actualSpaceCubeEquiv : SpaceModel→CubePoint)=actualSpaceCubeCL :=
    funext actual_spaceCubeEquiv_sameCL
  have S : MeasurePreserving actualSpaceCubeCL μ ν := by
    have V := actual_spaceCubeEquiv_preserves_cube_restrict D Dm
    rwa [EQ] at V
  refine ⟨d⁻¹,inv_pos.mpr d₀,?_⟩
  intro w wm w₀ wI
  obtain ⟨I,Pb⟩ := A.actual_same_physical_compact_chart_nonnegative_via_density p Um Ue
    d d₀ (fun y hy=>(B y (KU hy)).1) w wm w₀ wI
  let g := fun (y : CubePoint)=>w (F (actualSpaceCubeCL.symm y))
  have Fm : Measurable F := nullAreaChartExtension_measurable e p
  have gm : Measurable g := wm.comp (Fm.comp actualSpaceCubeCL.symm.continuous.measurable)
  have fp : (g ∘ actualSpaceCubeCL)=ᵐ[μ]w ∘ e.symm := by
    filter_upwards [ae_restrict_mem Um] with y hy
    change w (F (actualSpaceCubeCL.symm (actualSpaceCubeCL y)))=w (e.symm y)
    rw [actualSpaceCubeCL.symm_apply_apply]
    exact congrArg w (actual_native_chartExtension_reads_target e p (Ue hy))
  have If : Integrable (g ∘ actualSpaceCubeCL) μ := I.congr fp.symm
  have Ig : Integrable g ν := by
    rw [←S.map_eq]
    exact (integrable_map_measure gm.aestronglyMeasurable S.measurable.aemeasurable).mpr If
  have eq : g=ᵐ[ν]fun y=>w (e.symm (actualSpaceCubeCL.symm y)) := by
    filter_upwards [ae_restrict_mem Dm] with y hy
    have H : actualSpaceCubeCL.symm y∈U := by
      change actualSpaceCubeCL (actualSpaceCubeCL.symm y)∈D
      rwa [actualSpaceCubeCL.apply_symm_apply]
    change w (F (actualSpaceCubeCL.symm y))=_
    exact congrArg w (actual_native_chartExtension_reads_target e p (Ue H))
  refine ⟨Ig.congr eq,?_⟩
  change (∫ y,w (e.symm (actualSpaceCubeCL.symm y)) ∂ν)≤_
  rw [←integral_congr_ae eq,←S.map_eq,integral_map S.measurable.aemeasurable gm.aestronglyMeasurable]
  exact (integral_congr_ae fp).le.trans Pb

#print axioms actual_same_native_subwindow_paid_by_physical_h_density
end ActualSpatialMetricAtlas
end
end EMClassification.Tod3.SpinClifford