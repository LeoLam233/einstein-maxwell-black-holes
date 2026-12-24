import integration_tod3.RestActualLapseLocalStrongMaximum
import integration_tod3.RestActualLapseActualInverseElliptic
import integration_tod3.RestActualLapseActualDriftSmooth

/-! Global strong maximum principle for the original positive
stationary maximal lapse. The native Jacobi source is nonnegative
from the same physical curvature and Maxwell field. It is not an
abstract subsolution inserted as a premise. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_original_atlas_lapse_top_level_constant
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (q : Y) (U : ∀ y,N y≤N q) : ∀ y,N y=N q := by
  obtain ⟨Ns,N0,Q0,eq⟩ :=
    rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q C hDim
  have NC : Continuous N := by
    rw [continuous_iff_continuousAt]
    intro p
    let e := A.chart p
    have hp := A.memSource p
    have xT := e.map_source hp
    have D := (((Ns p) (e p) xT).contDiffAt (e.open_target.mem_nhds xT)).continuousAt
    have F := D.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds hp))
    apply F.congr
    filter_upwards [e.open_source.mem_nhds hp] with y hy
    change N (e.symm (e y))=N y
    rw [e.left_inv hy]
  let V : Set Y := {y | N y=N q}
  have VC : IsClosed V := isClosed_eq NC continuous_const
  have VO : IsOpen V := isOpen_iff_mem_nhds.mpr (fun p hp=>by
    let e := A.chart p
    let x := e p
    let h := A.metric p
    let u := N ∘ e.symm
    let k := fun z=>(h z)⁻¹
    let b := restMassPhysicalLapseDrift h
    have ps := A.memSource p
    have xT : x∈e.target := e.map_source ps
    have E0 : u x=N q := by
      change N (e.symm (e p))=N q
      rw [e.left_inv ps]
      exact hp
    obtain ⟨Ks,Bs⟩ := rest_mass_actual_lapse_principal_drift_same_chart_smooth h
      e.open_target (A.metricSmooth p) (A.metricPositive p)
    have S (z : SpaceModel) (hz : z∈e.target) : 0≤restMassLapseWrittenOperator k b u z := by
      have Z := e.open_target.mem_nhds hz
      have I (i j : Ix3) : DifferentiableAt ℝ (fun y=>(h y)⁻¹ i j) z :=
        (((Ks i j) z hz).contDiffAt Z).differentiableAt (by simp)
      have J (j : Ix3) : DifferentiableAt ℝ (fun y=>normCutSpatialPartial u y j) z :=
        ((((Ns p).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞)).clm_apply
          contDiffOn_const z hz).contDiffAt Z).differentiableAt (by simp)
      have E := rest_mass_actual_lapse_nondivergence_from_true_spatial_Levi_Civita h u z I J
      change restMassNativeLapseLaplacian h u z=restMassLapseWrittenOperator k b u z at E
      rw [←E,eq p z hz]
      exact mul_nonneg (Q0 _) (N0 _).le
    have Nloc := rest_mass_actual_written_elliptic_lapse_top_level_is_a_germ k b u
      e.open_target xT (N q) E0 (fun z _=>U (e.symm z)) (Ns p)
      (fun i j=>(((Ks i j) x xT).contDiffAt (e.open_target.mem_nhds xT)).continuousAt)
      (fun i=>((Bs i x xT).contDiffAt (e.open_target.mem_nhds xT)).continuousAt)
      (fun z hz=>((C p).actual_inverse_elliptic z hz).1)
      (fun z hz=>((C p).actual_inverse_elliptic z hz).2) S
    have H := (e.continuousOn.continuousAt (e.open_source.mem_nhds ps)).eventually Nloc
    filter_upwards [H,e.open_source.mem_nhds ps] with y hy ys
    change N (e.symm (e y))=N q at hy
    rw [e.left_inv ys] at hy
    exact hy)
  have VU : V=univ := (show IsClopen V from ⟨VC,VO⟩).eq_univ ⟨q,rfl⟩
  intro y
  exact show y∈V from VU.symm ▸ mem_univ y

#print axioms rest_mass_actual_original_atlas_lapse_top_level_constant
end
end EMClassification.Tod3.RestHarmonic
