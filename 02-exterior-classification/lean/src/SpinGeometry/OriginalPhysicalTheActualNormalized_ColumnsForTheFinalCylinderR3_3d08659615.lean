import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3
import C30RSeatSpin.OriginalPhysicalTheSameZeroTimeAngularStationaryColumnPreservesThePositiveThreeDimensionalCylinderUnderTheHorizontalTransformR2

/-! To use the real limiting annulus, the zeroth time slice of its
actual corotating four-metric must carry a positive three-Gram. The
original leading metric is evaluated in the same time, radial and two
screen columns; the angular drift disappears from this zero-time
restriction. The stationary limiting vector goes into the same
three-plane, with no new angular identification. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance
open scoped Topology Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase Y

private def originalStaticPhaseMetricCL (γ : Y→L[ℝ]Y→L[ℝ]ℝ)
    (Γ r : ℝ) (drift : Y) (Q : E→L[ℝ]P) : ChartBilinear :=
  let t := (ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)).comp Q
  let s := (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)).comp Q
  let a := (ContinuousLinearMap.fst ℝ ℝ Y).comp s
  let b := (ContinuousLinearMap.snd ℝ ℝ Y).comp s
  let c := b+(r • t).smulRight drift
  Γ • ((-r^2) • (t.smulRight t)+((r^2)⁻¹) • (a.smulRight a)) + γ.bilinearComp c c

private theorem originalStaticPhaseMetricCL_exact (γ : Y→L[ℝ]Y→L[ℝ]ℝ)
    (Γ r : ℝ) (drift : Y) (Q : E→L[ℝ]P) (u v : E) :
    originalStaticPhaseMetricCL γ Γ r drift Q u v=
      actualNHDegenerateStaticTimeModel γ Γ r drift (Q u) (Q v) := by
  simp only [originalStaticPhaseMetricCL,actualNHDegenerateStaticTimeModel,
    _root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,div_eq_mul_inv]
  simp [ContinuousLinearMap.fst,ContinuousLinearMap.snd] <;> ring_nf <;> simp

private theorem original_static_model_matrix_ext (G : Cov2) (z : E) (B : ChartBilinear)
    (rows : ∀i j : Ix4,G z i j=B (eAxis i) (eAxis j)) (u v : E) :
    chartB G z u v=B u v := by
  conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,chartB_eval,rows]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem the_actual_original_corotating_static_time_model_in_its_same_native_columns_supplies_the_positive_zero_time_plane_and_all_rank_transformed_Gram_prices
    (G : Cov2) (z : E) (γ : Y→L[ℝ]Y→L[ℝ]ℝ)
    (Γ r : ℝ) (Γ₀ : 0<Γ) (r₀ : 0<r) (drift y₀ : Y)
    (reader : E≃L[ℝ]P) (T : E) (Tread : reader T=(0,0,y₀))
    (sym : ∀u v : Y,γ u v=γ v u) (pos : ∀u:Y,u≠0→0<γ u u)
    (rows : ∀i j : Ix4,G z i j =
      actualNHDegenerateStaticTimeModel γ Γ r drift (reader (eAxis i)) (reader (eAxis j)))
    (D : ℝ) (D₀ : 0<D) :
    let raw := chartB G z
    let e : W→L[ℝ]P := (0:W→L[ℝ]ℝ).prod originalCylinderAxisCL.toContinuousLinearMap
    let J := reader.symm.toContinuousLinearMap.comp e
    let Y₀ := originalCylinderAxisCL.symm (0,y₀)
    let h : Matrix Ix3 Ix3 ℝ := fun i j=>nativeOriginalEndCylinderRankForm raw T D (J (endUnitAxis i)) (J (endUnitAxis j))
    T=J Y₀ ∧
    (∀u v : W,raw (J u) (J v)=Γ*((originalCylinderAxisCL u).1*(originalCylinderAxisCL v).1/r^2)+
      γ (originalCylinderAxisCL u).2 (originalCylinderAxisCL v).2) ∧
    (∀u v : W,raw (J u) (J v)=raw (J v) (J u)) ∧
    (∀u : W,u≠0→0<raw (J u) (J u)) ∧ h.transpose=h ∧ 0<h.det := by
  intro raw e J Y₀ h
  let B := originalStaticPhaseMetricCL γ Γ r drift reader.toContinuousLinearMap
  have row(i j : Ix4) : G z i j=B (eAxis i) (eAxis j) :=
    (rows i j).trans (originalStaticPhaseMetricCL_exact γ Γ r drift reader.toContinuousLinearMap (eAxis i) (eAxis j)).symm
  have metric (u v : E) : raw u v=actualNHDegenerateStaticTimeModel γ Γ r drift (reader u) (reader v) :=
    (original_static_model_matrix_ext G z B row u v).trans (originalStaticPhaseMetricCL_exact γ Γ r drift reader.toContinuousLinearMap u v)
  have je (u : W) : reader (J u)=(0,originalCylinderAxisCL u) := by
    change reader (reader.symm (0,originalCylinderAxisCL u))=_
    exact reader.apply_symm_apply _
  have tJ : T=J Y₀ := by
    apply reader.injective
    rw [Tread,je]
    change (0,0,y₀)=(0,originalCylinderAxisCL (originalCylinderAxisCL.symm (0,y₀)))
    rw [originalCylinderAxisCL.apply_symm_apply]
  have hread (u v : W) : raw (J u) (J v)=Γ*((originalCylinderAxisCL u).1*(originalCylinderAxisCL v).1/r^2)+
      γ (originalCylinderAxisCL u).2 (originalCylinderAxisCL v).2 := by
    rw [metric,je,je]
    simp [actualNHDegenerateStaticTimeModel]
  have hs (u v : W) : raw (J u) (J v)=raw (J v) (J u) := by
    rw [hread,hread,sym, mul_comm (originalCylinderAxisCL u).1 (originalCylinderAxisCL v).1]
  have hp (u : W) (u₀ : u≠0) : 0<raw (J u) (J u) := by
    rw [hread]
    let a := originalCylinderAxisCL u
    change 0<Γ*(a.1*a.1/r^2)+γ a.2 a.2
    have a0 : a≠0 := by
      intro ez
      apply u₀
      exact originalCylinderAxisCL.injective (ez.trans (originalCylinderAxisCL.map_zero).symm)
    have radial : 0≤Γ*(a.1*a.1/r^2) := mul_nonneg Γ₀.le (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
    by_cases an : a.2=0
    · have rn : a.1≠0 := by
        intro rr
        exact a0 (Prod.ext rr an)
      have rp : 0<Γ*(a.1*a.1/r^2) :=
        mul_pos Γ₀ (div_pos (mul_self_pos.mpr rn) (sq_pos_of_pos r₀))
      simpa only [an,map_zero,_root_.zero_apply,add_zero] using rp
    · exact add_pos_of_nonneg_of_pos radial (pos a.2 an)
  have H := the_identical_positive_physical_spatial_end_plane_and_its_tangent_stationary_column_have_a_positive_horizontal_cylinder_with_the_exact_rank_one_lower_factor raw J Y₀ D D₀ hs hp
  have he : h=(fun i j=>nativeOriginalEndCylinderRankForm raw (J Y₀) D (J (endUnitAxis i)) (J (endUnitAxis j))) := by
    ext i j
    change nativeOriginalEndCylinderRankForm raw T D (J (endUnitAxis i)) (J (endUnitAxis j))=_
    rw [tJ]
  refine ⟨tJ,hread,hs,hp,?_⟩
  rw [he]
  exact H.2

#print axioms the_actual_original_corotating_static_time_model_in_its_same_native_columns_supplies_the_positive_zero_time_plane_and_all_rank_transformed_Gram_prices

end
end EMClassification.Tod3.C30RSeatFlux
