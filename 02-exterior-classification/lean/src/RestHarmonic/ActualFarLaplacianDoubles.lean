import integration_tod3.RestActualFarPhysicalHessian
import integration_tod3.RestActualUniformNativeCoefficients

namespace EMClassification.Tod3.RestHarmonic
open Filter Set Metric Tod4
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-! Source doubling is now stated entirely in the original
written state. No estimate for a separately modelled field,
and no autonomous bound for the original Faraday tensor,
is used after the true quadratic system. -/
theorem rest_actual_joint_Laplacian_source_from_same_decay
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V)
    (δ K L M N : ℝ) (δ0 : 0<δ) (K0 : 0≤K) (L0 : 0≤L) (Lδ : L≤δ)
    (P : RestActualUniformCoefficientPack C.orientation δ K)
    (a0 : ∀ k,|C.state τ k x|≤L)
    (a1 : ∀ k i,|graphDir (endUnitAxis i) (C.state τ k) x|≤M)
    (a2 : ∀ k i j,|graphCoreHessian (C.state τ k) x i j|≤N)
    (k : RestPhysicalComponent) :
    |graphCoreLaplacian (C.state τ k) x|≤
      9*K*L*N+(Fintype.card RestSpatialJetIndex:ℝ)^2*K*M^2 := by
  let w := C.state τ
  let G := C.metric (restTimeWrittenSlice τ x)
  let A := C.principal τ x
  let M₀ := originalRestFlatMetric
  let F := C.actualQuadratic τ k x
  let B (i j : Ix3) := graphCoreHessian (w k) x i j
  let I (i j : Ix3) : ℝ := if i=j then 1 else 0
  let T := Fintype.card RestSpatialJetIndex
  have Gread : restActualAnnularStateMetric w x=G := rest_original_stationary_metric_is_same_state C τ x
  have hg : G∈closedBall M₀ δ := by
    rw [←Gread]
    exact rest_actual_annular_state_metric_closed_ball w x L δ L0 Lδ a0
  have gn : ‖G-M₀‖≤L :=
    (Matrix.norm_le_iff L0).mpr (fun a b=>by
      rw [Matrix.sub_apply,Real.norm_eq_abs]
      exact a0 (Sum.inl (a,b)))
  have hη : M₀∈closedBall M₀ δ := mem_closedBall_self δ0.le
  have aK (i j : Ix3) : |I i j-A i j|≤K*L := by
    have E := P.increment (Sum.inl (i,j)) G hg M₀ hη
    change |A i j-(M₀⁻¹) i.succ j.succ|≤_ at E
    unfold M₀ at E
    rw [rest_actual_flat_inverse_is_flat,rest_original_flat_spatial_slot] at E
    change |A i j-I i j|≤_ at E
    rw [abs_sub_comm]
    exact E.trans (mul_le_mul_of_nonneg_left gn K0)
  have D : graphCoreLaplacian (w k) x=F+∑ i,∑ j,(I i j-A i j)*B i j := by
    have E : (∑ i,∑ j,A i j*B i j)=F :=
      rest_actual_stationary_chart_same_quadratic_system C τ x hx k
    have U (i : Ix3) : (∑ j : Ix3,I i j*B i j)=B i i := by
      have P (j : Ix3) : I i j*B i j=if i=j then B i i else 0 := by
        by_cases h : i=j
        · subst j
          simp [I]
        · simp [I,h]
      simp_rw [P]
      simp
    change (∑ i,B i i)=_
    simp only [sub_mul,Finset.sum_sub_distrib,U]
    rw [E]
    ring
  have D' : |∑ i,∑ j,(I i j-A i j)*B i j|≤9*K*L*N := by
    refine (rest_abs_finite_double_sum_le _ (K*L*N) (fun i j=>?_)).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (aK i j) (a2 k i j) (abs_nonneg _) (mul_nonneg K0 L0)
    · norm_num
      ring
  have EF : F=restActualAnnularStateSource w C.orientation k x := by
    unfold F RestActualStationaryChart.actualQuadratic restActualAnnularStateSource
    dsimp only
    rw [Gread]
    rfl
  have F' : |F|≤(T:ℝ)^2*K*M^2 := by
    rw [EF]
    unfold restActualAnnularStateSource
    rw [Gread]
    refine (rest_abs_finite_double_sum_le _ (K*M*M) (fun i j=>?_)).trans_eq ?_
    · exact rest_abs_mul_three _ _ _ _ _ _ (P.magnitude (Sum.inr (k,i,j)) G hg)
        (a1 i.2 i.1) (a1 j.2 j.1)
    · ring
  rw [D]
  exact ((abs_add_le ..).trans (add_le_add F' D')).trans_eq (by ring)

theorem rest_actual_far_Laplacian_doubles_same_C1
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ b A R₀ : ℝ) (b0 : 0<b) (A0 : 0≤A)
    (outer : ∀ x : SpaceModel,R₀<‖x‖ → restTimeWrittenSlice τ x∈V)
    (hU : ∀ x : SpaceModel,R₀<‖x‖→∀ k,|C.state τ k x|≤A*‖x‖^(-b))
    (hD : ∀ x : SpaceModel,R₀<‖x‖→∀ k a,|graphDir (endUnitAxis a) (C.state τ k) x|≤A*‖x‖^(-b-1)) :
    ∃ T,∃ D≥0,∀ x : SpaceModel,T≤‖x‖→∀ k,
      |graphCoreLaplacian (C.state τ k) x|≤D*‖x‖^(-2-2*b) := by
  obtain ⟨Z,A₂,A₂0,H⟩ := rest_actual_far_physical_Hessian_from_same_C1 C τ b A R₀ b0 A0 outer hU hD
  obtain ⟨δ,δ0,K,K1,P⟩ := rest_actual_same_physics_uniform_metric_ball C.orientation
  have K0 : 0≤K := zero_le_one.trans K1
  have zsmall : Tendsto (fun r : ℝ=>A*r^(-b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop b0).const_mul A
  obtain ⟨R,Rsmall⟩ := eventually_atTop.1 (zsmall (Iio_mem_nhds δ0))
  let T := max (max Z R) (max (R₀+1) 1)
  let J : ℝ := Fintype.card RestSpatialJetIndex
  let D := 9*K*A*A₂+J^2*K*A^2
  have D0 : 0≤D := by unfold D; positivity
  refine ⟨T,D,D0,?_⟩
  intro x hx k
  let r := ‖x‖
  have rz : Z≤r := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have rr : R≤r := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have rfar : R₀<r := (lt_add_one _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have r0 : 0<r := zero_lt_one.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have L₀ : 0≤A*r^(-b) := by positivity
  obtain H' := rest_actual_joint_Laplacian_source_from_same_decay C τ x (outer x rfar) δ K
    (A*r^(-b)) (A*r^(-b-1)) (A₂*r^(-b-2)) δ0 K0 L₀ (Rsmall r rr).le P
    (hU x rfar) (hD x rfar) (H x rz) k
  refine H'.trans_eq ?_
  have p : r^(-b)*r^(-b-2)=r^(-2-2*b) := by
    rw [←Real.rpow_add r0]
    congr 1
    ring
  have q : (r^(-b-1))^2=r^(-2-2*b) := by
    rw [pow_two,←Real.rpow_add r0]
    congr 1
    ring
  change 9*K*(A*r^(-b))*(A₂*r^(-b-2))+J^2*K*(A*r^(-b-1))^2=D*r^(-2-2*b)
  calc
    _=9*K*A*A₂*(r^(-b)*r^(-b-2))+J^2*K*A^2*(r^(-b-1))^2 := by ring
    _=_ := by rw [p,q]; unfold D; ring

#print axioms rest_actual_joint_Laplacian_source_from_same_decay
#print axioms rest_actual_far_Laplacian_doubles_same_C1
end
end EMClassification.Tod3.RestHarmonic