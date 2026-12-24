import integration_tod3.RestActualAllOrderLaplaceQuadratic

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_ordinary_Laplace_iterated_same_derivative_words
    (U : Set SpaceModel) (O : IsOpen U) (f : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f U) (ds : List Ix3) (x : SpaceModel) (hx : x∈U) :
    restTrueCartesianIterated ds (graphCoreLaplacian f) x=
      ∑ i : Ix3,restTrueCartesianIterated (ds++[i,i]) f x := by
  let q := fun i y=>graphCoreHessian f y i i
  have qc (a : Ix3) : ContDiffOn ℝ ∞ (q a) U := rest_actual_repeated_Cartesian_smooth_on_open U O f F [a,a]
  change restTrueCartesianIterated ds (fun y=>∑ i : Ix3,q i y) x=_
  rw [rest_actual_iterated_Cartesian_finite_sum_on_open Finset.univ U O q (fun i _=>qc i) ds hx]
  exact Finset.sum_congr rfl (fun a _=>by
    rw [show ds++[a,a]=(ds++[a])++[a] by simp]
    rw [restTrueCartesianIterated_append_one,restTrueCartesianIterated_append_one]
    rfl)

theorem rest_actual_ordinary_Laplacian_derivative_true_scale
    (U V : Set SpaceModel) (U0 : IsOpen U) (V0 : IsOpen V) (f : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f V) (z : SpaceModel) (ρ : ℝ)
    (map : MapsTo (restScaledAnnularMap z ρ) U V) (ds : List Ix3)
    (x : SpaceModel) (hx : x∈U) :
    restTrueCartesianIterated ds (graphCoreLaplacian (restUncenteredAnnularScalar f z ρ)) x=
      ρ^(ds.length+2)*restTrueCartesianIterated ds (graphCoreLaplacian f)
        (restScaledAnnularMap z ρ x) := by
  have c : ContDiffOn ℝ ∞ (restUncenteredAnnularScalar f z ρ) U :=
    F.comp (rest_actual_scaled_annular_map_contDiff z ρ).contDiffOn map
  rw [rest_actual_ordinary_Laplace_iterated_same_derivative_words U U0 _ c ds x hx,
    rest_actual_ordinary_Laplace_iterated_same_derivative_words V V0 f F ds _ (map hx),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _=>by
    rw [rest_actual_repeated_Cartesian_derivative_on_true_affine_germ V U V0 U0 f F z ρ map (ds++[a,a]) x hx]
    simp only [List.length_append,List.length_cons,List.length_nil])

theorem rest_actual_far_same_physical_native_Laplacian_all_derivatives
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ A S : ℝ) (A0 : 0≤A)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (first : ∀ x : SpaceModel,S<‖x‖ → ∀ i,|C.state τ i x|≤A/‖x‖ ∧
      ∀ a,|graphDir (endUnitAxis a) (C.state τ i) x|≤A/‖x‖^2)
    (i : RestPhysicalComponent) (ds : List Ix3) :
    ∃ R,∃ K≥0,∀ x : SpaceModel,R<‖x‖ →
      |restTrueCartesianIterated ds (graphCoreLaplacian (C.state τ i)) x|≤K/‖x‖^(ds.length+4) := by
  let P := restActualPhysicalNativeSystem C.orientation
  let Ω := (restTimeWrittenSlice τ) ⁻¹' V
  let W := C.state τ
  let n := ds.length+2
  have S₀ : RestFiniteNativeSolution P Ω W := rest_actual_true_physical_18_state_solves_native_system C τ
  obtain ⟨e,e0,Q,Q0,Qb⟩ := rest_actual_normalized_ordinary_Laplacian_all_fixed_source_quadratic P i ds
  obtain ⟨δ,δ0,K,K0,N⟩ := rest_actual_native_all_fixed_Cartesian_derivatives_at_center n _ P
  let R := max (4*max S 1) (max (2*A/δ) (2*K*A/e))
  let A' := (4:ℝ)^n*Q*(2*K*A)^2
  have A'0 : 0≤A' := by unfold A'; positivity
  refine ⟨R,A',A'0,?_⟩
  intro x hx
  let r := ‖x‖
  let ρ := r/4
  let φ := restScaledAnnularMap x ρ
  let u := fun j=>restUncenteredAnnularScalar (W j) x ρ
  have r4 : 4≤r := by
    have E := (le_max_left (4*max S 1) (max (2*A/δ) (2*K*A/e))).trans hx.le
    linarith only [E,le_max_right S 1]
  have r0 : 0<r := (by norm_num : (0:ℝ)<4).trans_le r4
  have ρ0 : 0<ρ := div_pos r0 (by norm_num)
  have rS : S<r/2 := by
    have E := (le_max_left (4*max S 1) (max (2*A/δ) (2*K*A/e))).trans_lt hx
    linarith only [E,le_max_left S 1,le_max_right S 1]
  have far (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 2) : r/2≤‖φ y‖ :=
    rest_actual_same_far_annulus_minimum_radius x y r0 hy
  have maps : MapsTo φ (ball 0 2) Ω := fun y hy=>tail (φ y) (rS.trans_le (far y hy))
  have SS := S₀.physical_affine (ball 0 2) isOpen_ball x ρ maps
  let M := 2*A/r
  have M0 : 0≤M := by unfold M; positivity
  have Mδ : M≤δ := by
    have E : 2*A/δ≤r := ((le_max_left (2*A/δ) (2*K*A/e)).trans (le_max_right _ _)).trans hx.le
    have K := (div_le_iff₀ δ0).1 E
    apply (div_le_iff₀ r0).2
    simpa only [mul_comm δ r] using K
  have C1 : RestFiniteUnitC1 u M := by
    intro j y hy
    have hy2 := ball_subset_ball (by norm_num : (1:ℝ)≤2) hy
    have rY := far y hy2
    have bounds := first (φ y) (rS.trans_le rY) j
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
    have D := ((S₀.smooth j (φ y) (maps hy2)).contDiffAt (S₀.openPhysical.mem_nhds (maps hy2))).differentiableAt
      (by simp)
    have E := rest_actual_uncentered_annular_direction (W j) x y (endUnitAxis a) ρ D
    change |graphDir (endUnitAxis a) (restUncenteredAnnularScalar (W j) x ρ) y|≤M
    rw [E,abs_mul,abs_of_pos ρ0]
    exact (mul_le_mul_of_nonneg_left ((bounds.2 a).trans
      (div_le_div_of_nonneg_left A0 (sq_pos_of_pos (half_pos r0)) (pow_le_pow_left₀ (half_pos r0).le rY 2)))
      ρ0.le).trans p₂
  have KM0 : 0≤K*M := mul_nonneg K0 M0
  have KMe : K*M≤e := by
    have E : 2*K*A/e≤r := ((le_max_right (2*A/δ) (2*K*A/e)).trans (le_max_right _ _)).trans hx.le
    have H := (div_le_iff₀ e0).1 E
    change K*(2*A/r)≤e
    rw [←mul_div_assoc]
    exact (div_le_iff₀ r0).2 (by linarith only [H])
  have Wq : restActualCartesianArrayBound u 0 n (K*M) := N u M M0 Mδ SS C1
  have Qh := Qb _ u SS 0 (mem_ball_self (by norm_num)) (K*M) KM0 KMe Wq
  have E := rest_actual_ordinary_Laplacian_derivative_true_scale (ball 0 2) Ω isOpen_ball S₀.openPhysical
    (W i) (S₀.smooth i) x ρ maps ds 0 (mem_ball_self (by norm_num))
  have hφ : φ 0=x := by simp [φ,restScaledAnnularMap]
  change restTrueCartesianIterated ds (graphCoreLaplacian (u i)) 0=
    ρ^(ds.length+2)*restTrueCartesianIterated ds (graphCoreLaplacian (W i)) (φ 0) at E
  rw [hφ] at E
  rw [E,abs_mul,abs_of_nonneg (pow_nonneg ρ0.le _)] at Qh
  have B : |restTrueCartesianIterated ds (graphCoreLaplacian (W i)) x|≤Q*(K*M)^2/ρ^n :=
    (le_div_iff₀ (pow_pos ρ0 _)).2 (by
      simpa only [mul_comm (|restTrueCartesianIterated ds (graphCoreLaplacian (W i)) x|)] using Qh)
  have eq : Q*(K*M)^2/ρ^n=A'/r^(ds.length+4) := by
    unfold M ρ A'
    rw [div_pow,show ds.length+4=n+2 by rfl,pow_add]
    field_simp [r0.ne']
    ring
  rwa [eq] at B

#print axioms rest_actual_ordinary_Laplace_iterated_same_derivative_words
#print axioms rest_actual_ordinary_Laplacian_derivative_true_scale
#print axioms rest_actual_far_same_physical_native_Laplacian_all_derivatives
end
end EMClassification.Tod3.RestHarmonic
