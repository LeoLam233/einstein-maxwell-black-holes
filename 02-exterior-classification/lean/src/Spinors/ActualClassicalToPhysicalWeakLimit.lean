import integration_tod3.SpinActualStrongConnectionWeakLimit
import integration_tod3.SpinActualSmoothForcedScalar
import integration_tod3.SpinActualPeriodCellPoincare

/-! Connect actual classical spinor derivatives to their tested
weak equations on precisely the open cube, and pass to the chosen
strong L² limit with the same vanishing geometric residual. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem actual_classical_cube_derivative_tests_own_open
    (O : Opens CubePoint) (u : CubePoint→ℝ) (us : ContDiffOn ℝ ∞ u O) (k : Fin 3) :
    TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) u
      (chartDirectional (cubeCoordinate k) u) := by
  intro p hp
  let v := cubeCoordinate k
  let U := fun x=>p x*u x
  have sU : ContDiff ℝ ∞ U := smooth_local_coefficient_cutoff hp us
  have KU : HasCompactSupport U := hp.2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  have dU : (∫ x,chartDirectional v U x ∂cubeLebesgue)=0 :=
    actual_cube_compact_directional_integral_zero U (sU.of_le (by simp)) KU v
  have e (x : CubePoint) : chartDirectional v U x=
      chartDirectional v p x*u x+p x*chartDirectional v u x := by
    by_cases hx : x∈tsupport p
    · have Ud := ((us x (hp.2.2 hx)).contDiffAt (O.isOpen.mem_nhds (hp.2.2 hx))).differentiableAt (by simp)
      have T : HasFDerivAt U _ x := (hp.1.differentiable (by simp) x).hasFDerivAt.mul Ud.hasFDerivAt
      unfold chartDirectional
      rw [T.fderiv]
      simp only [add_apply,smul_apply,smul_eq_mul]
      ring
    · have off : p=ᶠ[𝓝 x](fun _=>0) :=
        (isClosed_tsupport p).isOpen_compl.eventually_mem hx |>.mono
          (fun _ h=>image_eq_zero_of_notMem_tsupport h)
      have Z : U=ᶠ[𝓝 x](fun _=>0) := off.mono fun y h=>by simp [U,show p y=0 from h]
      unfold chartDirectional
      rw [Z.fderiv_eq,off.fderiv_eq,show p x=0 from off.eq_of_nhds]
      simp
  let g := fun x=>chartDirectional v p x*u x
  let h := fun x=>p x*chartDirectional v u x
  have gi : Integrable g cubeLebesgue := by
    have cs : ContDiff ℝ ∞ g := smooth_local_coefficient_cutoff (hp.directional v) us
    exact cs.continuous.integrable_of_hasCompactSupport
      ((hp.directional v).2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
  have hi : Integrable h cubeLebesgue := by
    have H : h=(fun x=>chartDirectional v U x)-g := by
      funext x
      change _=chartDirectional v U x-(chartDirectional v p x*u x)
      rw [e]
      ring
    rw [H]
    exact (((sU.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      (KU.fderiv_apply ℝ v)).sub gi
  change (∫ x,h x ∂cubeLebesgue)=-(∫ x,g x ∂cubeLebesgue)
  simp_rw [e] at dU
  change (∫ x,g x+h x ∂cubeLebesgue)=0 at dU
  rw [integral_add gi hi] at dU
  linarith only [dU]

theorem actual_open_cube_tested_weak_congr_restrict
    (O : Opens CubePoint) (k : Fin 3) (u v d e : CubePoint→ℝ)
    (T : TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) u d)
    (Q : u=ᵐ[cubeLebesgue.restrict O] v)
    (D : d=ᵐ[cubeLebesgue.restrict O] e) :
    TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) v e := by
  intro p hp
  have a (q : CubePoint→ℝ) (s : SmoothLocalTest O q) (b : CubePoint→ℝ) :
      (∫ x,q x*b x ∂cubeLebesgue)=∫ x in O,q x*b x ∂cubeLebesgue := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    refine ae_of_all _ (fun x hx=>?_ )
    have off : x∉tsupport q := fun h=>hx (s.2.2 h)
    rw [image_eq_zero_of_notMem_tsupport off,zero_mul]
  have E : (∫ x,p x*e x ∂cubeLebesgue)=∫ x,p x*d x ∂cubeLebesgue := by
    rw [a p hp e,a p hp d]
    exact integral_congr_ae (D.symm.mono fun x h=>congrArg (fun w : ℝ=>p x*w) h)
  have V : (∫ x,chartDirectional (cubeCoordinate k) p x*v x ∂cubeLebesgue)=
      ∫ x,chartDirectional (cubeCoordinate k) p x*u x ∂cubeLebesgue := by
    rw [a _ (hp.directional _) v,a _ (hp.directional _) u]
    exact integral_congr_ae (Q.symm.mono fun x h=>congrArg (fun w : ℝ=>chartDirectional (cubeCoordinate k) p x*w) h)
  rw [E,V]
  exact T p hp

theorem actual_cube_smooth_connection_sequence_has_own_smooth_parallel_limit
    {J : Type*} [Fintype J] {O : Opens CubePoint} {x : CubePoint} (hx : x∈O)
    (A : Fin 3→J→J→CubePoint→ℝ) (AS : ∀ k i j,ContDiffOn ℝ ∞ (A k i j) O)
    (u : ℕ→J→CubePoint→ℝ) (us : ∀ n i,ContDiffOn ℝ ∞ (u n i) O)
    (U : ∀ n i,MemLp (u n i) 2 (cubeLebesgue.restrict O))
    (z : J→Lp ℝ 2 (cubeLebesgue.restrict O))
    (lim : ∀ i,Tendsto (fun n=>(U n i).toLp (u n i)) atTop (𝓝 (z i)))
    (e : ℕ→Fin 3→J→CubePoint→ℝ)
    (E : ∀ n k i,MemLp (e n k i) 2 (cubeLebesgue.restrict O))
    (el : ∀ k i,Tendsto (fun n=>∫ y in O,(e n k i y)^2 ∂cubeLebesgue) atTop (𝓝 0))
    (d : ∀ n k i y,y∈O→
      chartDirectional (cubeCoordinate k) (u n i) y=∑ j,A k i j y*u n j y+e n k i y) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆O ∧
      ∃ q : J→CubePoint→ℝ,(∀ i,ContDiff ℝ ∞ (q i)) ∧
      (∀ i,q i=ᵐ[cubeLebesgue.restrict W] z i) ∧
      ∀ k i y,y∈W→chartDirectional (cubeCoordinate k) (q i) y=∑ j,A k i j y*q j y := by
  let v := fun n i=>(U n i).toLp (u n i)
  let ξ := fun n k i=>(E n k i).toLp (e n k i)
  have S (k : Fin 3) (i : J) : Tendsto (fun n=>ξ n k i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have H := Real.continuous_sqrt.continuousAt.tendsto.comp (el k i)
    change Tendsto (fun n=>Real.sqrt (∫ y in O,(e n k i y)^2 ∂cubeLebesgue)) atTop (𝓝 (Real.sqrt 0)) at H
    have L (n : ℕ) : Real.sqrt (∫ y in O,(e n k i y)^2 ∂cubeLebesgue)=‖ξ n k i‖ := by
      rw [←show ‖ξ n k i‖^2=∫ y,(e n k i y)^2 ∂cubeLebesgue.restrict O by
        simpa only [ξ,Real.norm_eq_abs,sq_abs] using actual_Lp_norm_sq_integral (E n k i)]
      exact Real.sqrt_sq (norm_nonneg _)
    simpa only [L,Real.sqrt_zero] using H
  have Q (n : ℕ) (k : Fin 3) (i : J) :
      TestedWeakDerivative cubeLebesgue O (cubeCoordinate k) (v n i)
        (fun y=>∑ j,A k i j y*v n j y+ξ n k i y) := by
    have all : ∀ᵐ y ∂cubeLebesgue.restrict O,∀ j,v n j y=u n j y :=
      ae_all_iff.mpr (fun j=>MemLp.coeFn_toLp (U n j))
    refine actual_open_cube_tested_weak_congr_restrict O k _ _ _ _
      (actual_classical_cube_derivative_tests_own_open O (u n i) (us n i) k)
      (MemLp.coeFn_toLp (U n i)).symm ?_
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet,all,MemLp.coeFn_toLp (E n k i)]
      with y hy hj he
    change chartDirectional (cubeCoordinate k) (u n i) y=∑ j,A k i j y*v n j y+ξ n k i y
    simp only [hj,show ξ n k i y=e n k i y from he]
    exact d n k i y hy
  exact actual_local_strong_limits_with_small_connection_errors_are_smooth hx A AS v z ξ lim S Q

#print axioms actual_classical_cube_derivative_tests_own_open
#print axioms actual_open_cube_tested_weak_congr_restrict
#print axioms actual_cube_smooth_connection_sequence_has_own_smooth_parallel_limit
end
end EMClassification.Tod3.SpinWeak
