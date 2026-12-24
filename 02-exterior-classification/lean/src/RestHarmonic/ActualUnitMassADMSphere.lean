import integration_tod3.RestActualUnitMassStationaryChart
import TOD2_NORM_ACTUAL_ADM_SAME_FIELD_LIMIT_R6

/-! Unit mass is read from the actual same ADM sphere flux after the
physical dilation, not inferred from a separately normalized Ernst
coefficient. The Euclidean reference sphere and its orientation stay
fixed; each actual derivative contributes one factor of the dilation. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000

theorem rest_mass_actual_ADM_true_sphere_dilation_exact
    (h : SpaceModel→Matrix Ix3 Ix3 ℝ) (m r : ℝ) (m0 : m≠0)
    (D : ∀ n : NormADMUnitSphere,∀ i j,
      DifferentiableAt ℝ (fun x=>h x i j) ((m*r) • n.val)) :
    normOriginalADMSphereMass (fun x=>h (m • x)) r=
      m⁻¹*normOriginalADMSphereMass h (m*r) := by
  let M : SpaceModel→L[ℝ] SpaceModel := m • ContinuousLinearMap.id ℝ SpaceModel
  have P (n : NormADMUnitSphere) (k i j : Ix3) :
      normOriginalADMJet (fun x=>h (m • x)) r n k i j=
        m⁻¹*normOriginalADMJet h (m*r) n k i j := by
    let f := fun x=>h x i j
    let p := r • n.val
    have E : M p=(m*r) • n.val := by
      change m • (r • n.val)=(m*r) • n.val
      rw [smul_smul]
    have A : DifferentiableAt ℝ f (M p) := E.symm ▸ D n i j
    have F := (A.hasFDerivAt.comp p M.hasFDerivAt).fderiv
    unfold normOriginalADMJet
    change r^2*fderiv ℝ (f ∘ M) p (endUnitAxis k)=
      m⁻¹*((m*r)^2*fderiv ℝ f ((m*r) • n.val) (endUnitAxis k))
    rw [F,ContinuousLinearMap.comp_apply,E]
    change r^2*(fderiv ℝ f ((m*r) • n.val) (m • endUnitAxis k))=_
    rw [map_smul,smul_eq_mul]
    field_simp [m0]
  have J (n : NormADMUnitSphere) :
      normOriginalADMNormalFlux (normOriginalADMJet (fun x=>h (m • x)) r) n=
        m⁻¹*normOriginalADMNormalFlux (normOriginalADMJet h (m*r)) n := by
    unfold normOriginalADMNormalFlux
    simp only [P,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  unfold normOriginalADMSphereMass
  simp_rw [J,integral_const_mul]
  ring

theorem rest_mass_actual_unit_dilation_has_ADM_one_in_same_written_fields
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ S : ℝ)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (m : ℝ) (m0 : 0<m)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 m)) :
    Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut (C.toActualMassUnits m m0) (τ/m)))
      atTop (𝓝 1) := by
  let h := normActualMetricOnRestCut C τ
  have hNew : normActualMetricOnRestCut (C.toActualMassUnits m m0) (τ/m)=(fun x=>h (m • x)) := by
    funext x
    ext i j
    change C.metric (restActualMassCoordinateDilation m (restTimeWrittenSlice (τ/m) x)) i.succ j.succ=
      C.metric (restTimeWrittenSlice τ (m • x)) i.succ j.succ
    rw [rest_mass_actual_dilation_of_real_slice m τ m0.ne']
  have mTop : Tendsto (fun r : ℝ=>m*r) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c/m)] with r hr
    exact ((div_le_iff₀ m0).1 hr).trans_eq (mul_comm r m)
  have L := (adm.comp mTop).const_mul m⁻¹
  rw [inv_mul_cancel₀ m0.ne'] at L
  rw [hNew]
  apply L.congr'
  filter_upwards [mTop.eventually (eventually_gt_atTop (max S 0))] with r hr
  have R0 : 0<m*r := (le_max_right S 0).trans_lt hr
  symm
  apply rest_mass_actual_ADM_true_sphere_dilation_exact h m r m0.ne'
  intro n i j
  let x := (m*r) • n.val
  have n1 : ‖n.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using n.property
  have len : ‖x‖=m*r := by rw [show x=(m*r) • n.val from rfl,norm_smul,Real.norm_of_nonneg R0.le,n1,mul_one]
  have T : restTimeWrittenSlice τ x∈V := tail x ((le_max_left S 0).trans_lt (len.symm ▸ hr))
  have D := ((C.metricSmooth i.succ j.succ _ T).contDiffAt (C.isOpen.mem_nhds T)).differentiableAt (by simp)
  exact D.comp x (rest_time_written_slice_hasFDerivAt τ x).differentiableAt

#print axioms rest_mass_actual_ADM_true_sphere_dilation_exact
#print axioms rest_mass_actual_unit_dilation_has_ADM_one_in_same_written_fields
end
end EMClassification.Tod3.RestHarmonic
