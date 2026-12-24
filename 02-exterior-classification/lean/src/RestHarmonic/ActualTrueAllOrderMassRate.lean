import integration_tod3.RestActualNativeDerivativeBootstrap
import integration_tod3.RestActualTrueNativeSystem
import integration_tod3.RestActualPhysicalFiniteNewtonIteration

/-! The original same eighteenth field jet has every fixed
Cartesian derivative at its sharp mass order r^{-1-k}.
No regularity rate is added to the C¹ input. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_same_far_annulus_minimum_radius
    (x y : SpaceModel) (r0 : 0<‖x‖) (hy : y∈ball (0:SpaceModel) 2) :
    ‖x‖/2≤‖restScaledAnnularMap x (‖x‖/4) y‖ := by
  let r := ‖x‖
  let R := r/4
  let φ := restScaledAnnularMap x R
  have R0 : 0<R := div_pos r0 (by norm_num)
  have H : ‖y‖<2 := by simpa only [dist_zero_right] using mem_ball.mp hy
  have D : ‖φ y-x‖=R*‖y‖ := by
    change ‖x+R • y-x‖=_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg R0.le]
  have E : ‖φ y-x‖<r/2 := by
    rw [D]
    have t := mul_lt_mul_of_pos_left H R0
    change (r/4)*‖y‖<(r/4)*2 at t
    change (r/4)*‖y‖<_
    linarith only [t]
  have H' := norm_add_le (x-φ y) (φ y)
  rw [sub_add_cancel,norm_sub_rev] at H'
  change r≤_ at H'
  linarith only [E,H']

theorem rest_actual_far_same_physical_all_Cartesian_sharp_mass_order
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ A S : ℝ) (A0 : 0≤A)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (first : ∀ x : SpaceModel,S<‖x‖→ ∀ i,|C.state τ i x|≤A/‖x‖ ∧
      ∀ a,|graphDir (endUnitAxis a) (C.state τ i) x|≤A/‖x‖^2)
    (n : ℕ) :
    ∃ R,∃ K≥0,∀ x : SpaceModel,R<‖x‖→ ∀ i (dirs : List Ix3),dirs.length≤n→
      |restTrueCartesianIterated dirs (C.state τ i) x|≤K/‖x‖^(dirs.length+1) := by
  let P := restActualPhysicalNativeSystem C.orientation
  let Ω := (restTimeWrittenSlice τ) ⁻¹' V
  let W := C.state τ
  have Hsol : RestFiniteNativeSolution P Ω W := rest_actual_true_physical_18_state_solves_native_system C τ
  obtain ⟨e,e0,J,J0,N⟩ := rest_actual_native_all_fixed_Cartesian_derivatives_at_center n _ P
  let R₁ := max (4*max S 1) (2*A/e+1)
  let K := (4:ℝ)^n*(2*J*A)
  have K0 : 0≤K := by unfold K; positivity
  refine ⟨R₁,K,K0,?_⟩
  intro x hx i dirs hdirs
  let r := ‖x‖
  let ρ := r/4
  let φ := restScaledAnnularMap x ρ
  let u := fun j=>restUncenteredAnnularScalar (W j) x ρ
  have r4 : 4≤r := by
    have E := (le_max_left (4*max S 1) (2*A/e+1)).trans hx.le
    linarith only [E,le_max_right S 1]
  have r0 : 0<r := (by norm_num : (0:ℝ)<4).trans_le r4
  have ρ0 : 0<ρ := div_pos r0 (by norm_num)
  have rS : S<r/2 := by
    have R := (le_max_left (4*max S 1) (2*A/e+1)).trans_lt hx
    linarith only [R,le_max_left S 1,le_max_right S 1]
  have far (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 2) : r/2≤‖φ y‖ :=
    rest_actual_same_far_annulus_minimum_radius x y r0 hy
  have maps : MapsTo φ (ball 0 2) Ω := fun y hy=>tail (φ y) (rS.trans_le (far y hy))
  have Ssol := Hsol.physical_affine (ball 0 2) isOpen_ball x ρ maps
  let M := 2*A/r
  have M0 : 0≤M := by unfold M; positivity
  have Me : M≤e := by
    have E : 2*A/e≤r :=
      (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans ((le_max_right _ _).trans hx.le)
    have K := (div_le_iff₀ e0).1 E
    apply (div_le_iff₀ r0).2
    simpa only [mul_comm e r] using K
  have C1 : RestFiniteUnitC1 u M := by
    intro j y hy
    have hy2 := ball_subset_ball (by norm_num : (1:ℝ)≤2) hy
    have rY := far y hy2
    have bounds := first (φ y) (rS.trans_le rY) j
    have Y0 : 0<‖φ y‖ := (half_pos r0).trans_le rY
    have p₁ : A/(r/2)=M := by unfold M; field_simp [r0.ne']
    have p₂ : ρ*(A/(r/2)^2)≤M := by
      have J : ρ*(A/(r/2)^2)=A/r := by
        unfold ρ
        field_simp [r0.ne']
        ring
      rw [J]
      exact div_le_div_of_nonneg_right (by linarith only [A0]) r0.le
    refine ⟨bounds.1.trans ((div_le_div_of_nonneg_left A0 (half_pos r0) rY).trans_eq p₁),?_⟩
    intro a
    have D := ((Hsol.smooth j (φ y) (maps hy2)).contDiffAt (Hsol.openPhysical.mem_nhds (maps hy2))).differentiableAt
      (by simp)
    have E := rest_actual_uncentered_annular_direction (W j) x y (endUnitAxis a) ρ D
    change |graphDir (endUnitAxis a) (restUncenteredAnnularScalar (W j) x ρ) y|≤M
    rw [E,abs_mul,abs_of_pos ρ0]
    exact (mul_le_mul_of_nonneg_left ((bounds.2 a).trans
      (div_le_div_of_nonneg_left A0 (sq_pos_of_pos (half_pos r0)) (pow_le_pow_left₀ (half_pos r0).le rY 2)))
      ρ0.le).trans p₂
  have E := N u M M0 Me Ssol C1 i dirs hdirs
  have A' := rest_actual_repeated_Cartesian_derivative_on_true_affine_germ Ω (ball 0 2)
    Hsol.openPhysical isOpen_ball (W i) (Hsol.smooth i) x ρ maps dirs 0 (mem_ball_self (by norm_num))
  have hφ : φ 0=x := by simp [φ,restScaledAnnularMap]
  change restTrueCartesianIterated dirs (u i) 0=ρ^dirs.length*restTrueCartesianIterated dirs (W i) (φ 0) at A'
  rw [hφ] at A'
  rw [A',abs_mul,abs_of_nonneg (pow_nonneg ρ0.le _)] at E
  have B : |restTrueCartesianIterated dirs (W i) x|≤(J*M)/(ρ^dirs.length) :=
    (le_div_iff₀ (pow_pos ρ0 _)).2 (by simpa only [mul_comm (|restTrueCartesianIterated dirs (W i) x|)] using E)
  have eq : (J*M)/(ρ^dirs.length)=((4:ℝ)^dirs.length*(2*J*A))/r^(dirs.length+1) := by
    unfold M ρ
    rw [div_pow,pow_succ]
    field_simp [r0.ne']
  rw [eq] at B
  exact B.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hdirs) (by positivity)) (pow_nonneg r0.le _))

#print axioms rest_actual_same_far_annulus_minimum_radius
#print axioms rest_actual_far_same_physical_all_Cartesian_sharp_mass_order
end
end EMClassification.Tod3.RestHarmonic
