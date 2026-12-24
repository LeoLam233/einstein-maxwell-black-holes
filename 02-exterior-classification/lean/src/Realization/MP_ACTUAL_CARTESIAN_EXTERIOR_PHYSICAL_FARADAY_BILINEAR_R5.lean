import TOD2_REALIZATION_MP_ACTUAL_OPEN_MANIFOLD_SMOOTH_SIGNATURE_R8
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_REAL_TAIL_ELECTROVAC_R7

/-! The same original Cartesian Maxwell field, in its actual tangent
bundle, is exactly d(H⁻¹)∧dτ evaluated on the native velocity
vectors. This is the genuine old exterior side of the signed q map. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace Matrix ConverseGlue
open scoped ContDiff Manifold Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_dH_is_same_native_gradient_contraction (P:MPCenters k)
    (x:P.Exterior) (u:Spatial) :
    P.dH x u=∑j:Ix3,P.actualMPAmbientAxisGradient x.val j*u j := by
  unfold dH actualMPAmbientAxisGradient spatialDot
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [mpActualCoulombGradient,mpActualAmbientRadius,spatialDot,Pi.sub_apply,
    div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_mp_cartesian_original_Faraday_bilinear (P:MPCenters k)
    (x:P.actualMPExteriorOpen) (u v:E) :
    chartB P.actualMPFullNativeFaraday x.val u v=
      P.maxwell ⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
        (axisRead 0 u,normMPNativeSpatialProjection u) (axisRead 0 v,normMPNativeSpatialProjection v) := by
  let y:P.Exterior:=⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩
  let h:=P.H y
  have H : P.actualMPFullNativeH x.val=h := P.actualMPAmbientH_is_original_H y
  have U (j:Ix3) : P.actualMPFullNativeLogGradient x.val j=P.actualMPAmbientAxisGradient y.val j/h := by
    change P.actualMPAmbientAxisGradient y.val j/P.actualMPFullNativeH x.val=_ 
    rw [H]
  rw [chartB_eval,show P.actualMPFullNativeFaraday x.val=
      mpStaticLogElectricFaraday (P.actualMPFullNativeH x.val) (P.actualMPFullNativeLogGradient x.val) from rfl,H]
  unfold maxwell
  rw [P.mp_actual_original_dH_is_same_native_gradient_contraction,P.mp_actual_original_dH_is_same_native_gradient_contraction]
  simp only [Fin.sum_univ_succ,mpStaticLogElectricFaraday,Fin.cases_zero,Fin.cases_succ,
    Fin.sum_univ_zero,add_zero,zero_add,zero_mul,U,zpow_neg,div_eq_mul_inv]
  simp [normMPNativeSpatialProjection,axisRead,←inv_pow]
  change _ = -(h⁻¹^2 * ((P.actualMPAmbientAxisGradient y.val 0 * u.ofLp 1 +
      (P.actualMPAmbientAxisGradient y.val 1 * u.ofLp 2 + P.actualMPAmbientAxisGradient y.val 2 * u.ofLp 3)) * v.ofLp 0 -
    (P.actualMPAmbientAxisGradient y.val 0 * v.ofLp 1 +
      (P.actualMPAmbientAxisGradient y.val 1 * v.ofLp 2 + P.actualMPAmbientAxisGradient y.val 2 * v.ofLp 3)) * u.ofLp 0))
  ring

theorem actual_mp_cartesian_true_exterior_electrovac_flags (P:MPCenters k) :
    let O:=(P.actualMPExteriorOpen:Set E)
    let g:=P.actualMPFullNativeMetric
    let F:=P.actualMPFullNativeFaraday
    (∀i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O) ∧
    (∀i j,ContDiffOn ℝ ∞ (fun x=>F x i j) O) ∧
    (∀x,(g x).transpose=g x) ∧
    (∀x∈O,(F x).transpose= -F x) ∧
    (∀x∈O,(g x).det<0) ∧
    ∀x∈O,EinsteinMaxwellAt g F x := by
  intro O g F
  have sf (z:E) : (F z).transpose= -F z := by
    ext a b
    change mpStaticLogElectricFaraday _ _ b a= -mpStaticLogElectricFaraday _ _ a b
    refine Fin.cases ?_ (fun a=>?_) a <;> refine Fin.cases ?_ (fun b=>?_) b <;>
      simp [mpStaticLogElectricFaraday]
  have sg (z:E) : (g z).transpose=g z := by
    ext a b
    change mpStaticNativeMetric _ b a=mpStaticNativeMetric _ a b
    by_cases h:a=b
    · subst b
      rfl
    · simp [mpStaticNativeMetric,h,Ne.symm h]
  have det (z:E) (Z:z∈O) : (g z).det<0 := by
    let p:P.actualMPExteriorOpen:=⟨z,Z⟩
    have T : z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source (mem_extChartAt_source p)
    have H:=norm_actual_original_coordTensor_metric_det_negative P.actualMPManifoldExteriorMetric
      P.actual_mp_manifold_ext_same_observer_signature_and_contraction.1 p z T
    have A : coordTensor P.actualMPManifoldExteriorMetric p z=g z :=
      P.actual_mp_manifold_ext_physically_written_slots g p T
    exact A ▸ H
  refine ⟨fun i j z Z=>((P.actual_mp_manifold_exterior_native_coefficients_smooth ⟨z,Z⟩).1 i j).contDiffWithinAt,
    fun i j z Z=>((P.actual_mp_manifold_exterior_native_coefficients_smooth ⟨z,Z⟩).2 i j).contDiffWithinAt,
    sg,fun z _=>sf z,det,fun z Z=>?_⟩
  let x:P.actualMPExteriorOpen:=⟨z,Z⟩
  exact P.actualMP_EinsteinMaxwellAt_on_true_exterior z
    ⟨normMPNativeSpatialProjection z,P.actual_mp_exterior_in_original_spatial_model x⟩ rfl

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_dH_is_same_native_gradient_contraction
#print axioms EMClassification.MPCenters.actual_mp_cartesian_original_Faraday_bilinear
#print axioms EMClassification.MPCenters.actual_mp_cartesian_true_exterior_electrovac_flags
