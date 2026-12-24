import integration_tod3.RestActualRemainderHessianLogStep
import integration_tod3.RestActualMassPoleHarmonic
import integration_tod3.RestActualTwistCriticalAssembly

/-! The full fixed-order O_infty(r^-2 log r) estimate in C30R
uses the same W, its same mass coefficient, and the true
source of the original physical equation. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_clear_direction_sub_local_smooth
    (U : Set SpaceModel) (O : IsOpen U) (f g : SpaceModel→ℝ) (F : ContDiffOn ℝ ∞ f U)
    (G : ContDiffOn ℝ ∞ g U) (a : Ix3) :
    EqOn (graphDir (endUnitAxis a) (fun y=>f y-g y))
      (fun y=>graphDir (endUnitAxis a) f y-graphDir (endUnitAxis a) g y) U := by
  intro x hx
  have d := ((F x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have e := ((G x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have E := (d.hasFDerivAt.sub e.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>f y-g y) x=_ at E
  unfold graphDir
  rw [E]
  rfl

theorem rest_actual_clear_ordinary_Laplacian_sub_smooth
    (U : Set SpaceModel) (O : IsOpen U) (f g : SpaceModel→ℝ) (F : ContDiffOn ℝ ∞ f U)
    (G : ContDiffOn ℝ ∞ g U) :
    EqOn (graphCoreLaplacian (fun y=>f y-g y)) (fun y=>graphCoreLaplacian f y-graphCoreLaplacian g y) U := by
  intro x hx
  change (∑ i : Ix3,graphCoreHessian (fun y=>f y-g y) x i i)=
    (∑ i : Ix3,graphCoreHessian f x i i)-(∑ i : Ix3,graphCoreHessian g x i i)
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _=>?_ )
  let D := graphDir (endUnitAxis a)
  have h := rest_actual_clear_direction_sub_local_smooth U O f g F G a
  have E : D (fun y=>f y-g y)=ᶠ[𝓝 x](fun y=>D f y-D g y) :=
    (O.eventually_mem hx).mono (fun y hy=>h hy)
  have SF := rest_actual_ordinary_direction_smooth_on_open U O f F a
  have SG := rest_actual_ordinary_direction_smooth_on_open U O g G a
  change D (D (fun y=>f y-g y)) x=D (D f) x-D (D g) x
  have e := rest_actual_clear_direction_sub_local_smooth U O (D f) (D g) SF SG a hx
  change D (fun y=>D f y-D g y) x=_ at e
  refine Eq.trans ?_ e
  unfold D graphDir at E ⊢
  rw [E.fderiv_eq]

theorem rest_actual_same_log_remainder_bootstrap_from_physical_poisson
    (r : ℝ) (v f : SpaceModel→ℝ)
    (V : ContDiffOn ℝ ∞ v (restActualExteriorOpen r))
    (F : ContDiffOn ℝ ∞ f (restActualExteriorOpen r))
    (eq : EqOn (graphCoreLaplacian v) f (restActualExteriorOpen r))
    (start : restActualOrdinaryLogRate v 2)
    (start₁ : ∀ a : Ix3,restActualOrdinaryLogRate (graphDir (endUnitAxis a) v) 3)
    (sources : ∀ ds : List Ix3,restActualOrdinaryPureRate (restTrueCartesianIterated ds f) (ds.length+4)) :
    ∀ ds : List Ix3,restActualOrdinaryLogRate (restTrueCartesianIterated ds v) (ds.length+2) := by
  let U := restActualExteriorOpen r
  have O : IsOpen U := rest_actual_exterior_isOpen r
  have step (ds : List Ix3)
      (h : restActualOrdinaryLogRate (restTrueCartesianIterated ds v) (ds.length+2)) (a b : Ix3) :
      restActualOrdinaryLogRate (restTrueCartesianIterated (a::b::ds) v) ((a::b::ds).length+2) := by
    let w := restTrueCartesianIterated ds v
    let g := restTrueCartesianIterated ds f
    have wS := rest_actual_repeated_Cartesian_smooth_on_open U O v V ds
    have gS := rest_actual_repeated_Cartesian_smooth_on_open U O f F ds
    have E : EqOn (graphCoreLaplacian w) g U :=
      (rest_actual_clear_Laplacian_commutes_actual_Cartesian_word U O v V ds).trans
        (rest_actual_repeated_Cartesian_congr_open U O _ _ eq ds)
    have source₁ (i : Ix3) : restActualOrdinaryPureRate (graphDir (endUnitAxis i) g) (ds.length+2+3) := by
      have X := sources (i::ds)
      change restActualOrdinaryPureRate (graphDir (endUnitAxis i) g) ((ds.length+1)+4) at X
      exact X
    have X := rest_actual_ordinary_Hessian_propagates_sharp_log_rate r w g (ds.length+2) wS gS E h
      (sources ds) source₁ a b
    exact X
  have bound (n : ℕ) : ∀ ds : List Ix3,ds.length≤n→
      restActualOrdinaryLogRate (restTrueCartesianIterated ds v) (ds.length+2) := by
    induction n with
    | zero =>
      intro ds h
      have e := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
      rw [e]
      exact start
    | succ n ih =>
      intro ds h
      cases ds with
      | nil => exact start
      | cons a ds =>
        cases ds with
        | nil => exact start₁ a
        | cons b ds =>
          have P : ds.length≤n := by simp only [List.length_cons] at h; omega
          exact step ds (ih ds P) a b
  intro ds
  exact bound ds.length ds le_rfl

theorem rest_actual_same_critical_field_has_full_log_expansion
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∀ (i : RestPhysicalComponent) (ds : List Ix3),
      restActualOrdinaryLogRate (restTrueCartesianIterated ds (restActualCriticalRemainder L i))
        (ds.length+2) := by
  let R := max S (max (2*L.radius) 2)
  let U := restActualExteriorOpen R
  have O : IsOpen U := rest_actual_exterior_isOpen R
  have uR (x : SpaceModel) (hx : x∈U) : restTimeWrittenSlice τ x∈V :=
    tail x ((le_max_left _ _).trans_lt hx)
  have out (x : SpaceModel) (hx : x∈U) : max (2*L.radius) 2<‖x‖ := (le_max_right _ _).trans_lt hx
  have nz (x : SpaceModel) (hx : x∈U) : x≠0 := norm_pos_iff.mp
    ((by norm_num : (0:ℝ)<2).trans_le ((le_max_right _ _).trans (out x hx).le))
  obtain ⟨A,A0,J⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  have L12 : max (2*L.radius) 1 ≤ max (2*L.radius) 2 := max_le_max le_rfl (by norm_num)
  have first (x : SpaceModel) (hx : x∈U) := J x (L12.trans_lt (out x hx))
  obtain ⟨B,B0,P⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  intro i
  let u := C.state τ i
  let μ := actualRestCriticalCoefficient (restOuterFilledTail L.radius u)
  let v := restActualCriticalRemainder L i
  let f := graphCoreLaplacian u
  have uS : ContDiffOn ℝ ∞ u U := rest_original_stationary_state_smooth C τ i U uR
  have poleS : ContDiffOn ℝ ∞ (restActualPureMonopole μ) U :=
    fun x hx=>(rest_actual_pole_smooth_on_nonzero μ x (nz x hx)).contDiffWithinAt
  have vS : ContDiffOn ℝ ∞ v U := uS.sub poleS
  have fS : ContDiffOn ℝ ∞ f U := by
    unfold f graphCoreLaplacian
    exact ContDiffOn.sum (fun a _=>rest_actual_repeated_Cartesian_smooth_on_open U O u uS [a,a])
  have eq : EqOn (graphCoreLaplacian v) f U := by
    have E := rest_actual_clear_ordinary_Laplacian_sub_smooth U O u (restActualPureMonopole μ) uS poleS
    intro x hx
    change graphCoreLaplacian (fun y=>u y-restActualPureMonopole μ y) x=_
    rw [E hx]
    change graphCoreLaplacian u x-graphCoreLaplacian (restActualPureMonopole μ) x = f x
    rw [rest_actual_pole_harmonic_on_nonzero μ x (nz x hx),sub_zero]
  have start : restActualOrdinaryLogRate v 2 := ⟨R,B,B0,fun x hx=>(P x (out x hx) i).1⟩
  have start₁ (a : Ix3) : restActualOrdinaryLogRate (graphDir (endUnitAxis a) v) 3 := by
    refine ⟨R,B,B0,?_⟩
    intro x hx
    have E := rest_actual_clear_direction_sub_local_smooth U O u (restActualPureMonopole μ) uS poleS a hx
    change graphDir (endUnitAxis a) v x=graphDir (endUnitAxis a) u x-
      graphDir (endUnitAxis a) (restActualPureMonopole μ) x at E
    rw [E,rest_actual_pole_gradient_exact μ x (nz x hx) a]
    have H := (P x (out x hx) i).2 a
    change |graphDir (endUnitAxis a) u x+μ*‖x‖^(-3:ℝ)*x a|≤_ at H
    rw [show graphDir (endUnitAxis a) u x-(-μ*‖x‖^(-3:ℝ)*x a) =
      graphDir (endUnitAxis a) u x+μ*‖x‖^(-3:ℝ)*x a by ring]
    exact H
  have sources (ds : List Ix3) :
      restActualOrdinaryPureRate (restTrueCartesianIterated ds f) (ds.length+4) :=
    rest_actual_far_same_physical_native_Laplacian_all_derivatives C τ A R A0 uR first i ds
  exact rest_actual_same_log_remainder_bootstrap_from_physical_poisson R v f vS fS eq start start₁ sources

#print axioms rest_actual_clear_ordinary_Laplacian_sub_smooth
#print axioms rest_actual_same_log_remainder_bootstrap_from_physical_poisson
#print axioms rest_actual_same_critical_field_has_full_log_expansion
end
end EMClassification.Tod3.RestHarmonic
