import integration_tod3.RestActualNativeSystemIteration

/-! Ordinary Leibniz/chain rules on the same physical open germ.
A zero-at-flat smooth factor remains zero at flat after taking a
true spatial derivative and including the differentiated fields. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_repeated_Cartesian_congr_open
    (U : Set SpaceModel) (O : IsOpen U) (f g : SpaceModel→ℝ) (h : EqOn f g U)
    (d : List Ix3) : EqOn (restTrueCartesianIterated d f) (restTrueCartesianIterated d g) U := by
  induction d with
  | nil => exact h
  | cons a d ih =>
    intro x hx
    have E : restTrueCartesianIterated d f=ᶠ[𝓝 x]restTrueCartesianIterated d g :=
      (O.eventually_mem hx).mono (fun _ h=>ih h)
    change graphDir (endUnitAxis a) (restTrueCartesianIterated d f) x=
      graphDir (endUnitAxis a) (restTrueCartesianIterated d g) x
    unfold graphDir
    rw [E.fderiv_eq]

theorem rest_actual_repeated_Cartesian_add_open
    (U : Set SpaceModel) (O : IsOpen U) (f g : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f U) (G : ContDiffOn ℝ ∞ g U) (ds : List Ix3) :
    EqOn (restTrueCartesianIterated ds (fun y=>f y+g y))
      (fun y=>restTrueCartesianIterated ds f y+restTrueCartesianIterated ds g y) U := by
  induction ds with
  | nil => intro x _; rfl
  | cons a ds ih =>
    intro x hx
    let f' := restTrueCartesianIterated ds f
    let g' := restTrueCartesianIterated ds g
    have E : restTrueCartesianIterated ds (fun y=>f y+g y)=ᶠ[𝓝 x](fun y=>f' y+g' y) :=
      (O.eventually_mem hx).mono (fun _ h=>ih h)
    have df : DifferentiableAt ℝ f' x := (((rest_actual_repeated_Cartesian_smooth_on_open U O f F ds)
      x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
    have dg : DifferentiableAt ℝ g' x := (((rest_actual_repeated_Cartesian_smooth_on_open U O g G ds)
      x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
    change graphDir (endUnitAxis a) (restTrueCartesianIterated ds (fun y=>f y+g y)) x=
      graphDir (endUnitAxis a) f' x+graphDir (endUnitAxis a) g' x
    unfold graphDir
    rw [E.fderiv_eq]
    exact DFunLike.congr_fun (df.hasFDerivAt.add dg.hasFDerivAt).fderiv _

theorem rest_actual_native_state_read_smooth_on
    {I : Type*} [Fintype I] (U : Set SpaceModel) (u : I→SpaceModel→ℝ)
    (h : ∀ i,ContDiffOn ℝ ∞ (u i) U) : ContDiffOn ℝ ∞ (restNativeValue u) U := by
  exact contDiffOn_pi.mpr h

theorem rest_actual_directional_native_factor_on_augmented_state
    {I : Type*} [Fintype I] (U : Set SpaceModel) (O : IsOpen U)
    (u : I→SpaceModel→ℝ) (h : ∀ i,ContDiffOn ℝ ∞ (u i) U)
    (Ω : Set (I→ℝ)) (hΩ : IsOpen Ω) (f : (I→ℝ)→ℝ) (hf : ContDiffOn ℝ ∞ f Ω)
    (map : MapsTo (restNativeValue u) U Ω) (a : Ix3) :
    EqOn (graphDir (endUnitAxis a) (f ∘ restNativeValue u))
      (fun x=>fderiv ℝ f (restNativeAugmentReadOld (restNativeValue (restNativeAugment u) x))
        (restNativeAugmentReadDerivative (restNativeValue (restNativeAugment u) x) a)) U := by
  intro x hx
  exact rest_actual_state_composition_derivative u f x (endUnitAxis a)
    (fun i=>((h i x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    (((hf _ (map hx)).contDiffAt (hΩ.mem_nhds (map hx))).differentiableAt (by simp))

theorem rest_actual_zero_factor_from_finite_zeroth_bound
    {I : Type*} [Fintype I] (Ω : Set (I→ℝ)) (O : IsOpen Ω) (o : (0:I→ℝ)∈Ω)
    (f : (I→ℝ)→ℝ) (F : ContDiffOn ℝ ∞ f Ω) (fz : f 0=0) :
    ∃ ε>0,∃ K≥0,∀ (v : I→ℝ) (M : ℝ),0≤M→M≤ε→(∀ i,|v i|≤M)→|f v|≤K*M := by
  obtain ⟨ε,e0,K,K0,_,_,L⟩ := rest_actual_finite_smooth_coefficients_uniform
    Ω O (fun _ : Unit=>f) (fun _=>F) 0 o
  refine ⟨ε,e0,K,K0,?_⟩
  intro v M M0 Me V
  have B : ‖v‖≤M := (pi_norm_le_iff_of_nonneg M0).2 (fun i=>by simpa only [Real.norm_eq_abs] using V i)
  have vB : v∈closedBall (0:I→ℝ) ε := mem_closedBall.mpr (by rw [dist_zero_right]; exact B.trans Me)
  have E := L () v vB 0 (mem_closedBall_self e0.le)
  simp only [fz,sub_zero] at E
  exact E.trans (mul_le_mul_of_nonneg_left B K0)

#print axioms rest_actual_repeated_Cartesian_congr_open
#print axioms rest_actual_repeated_Cartesian_add_open
#print axioms rest_actual_directional_native_factor_on_augmented_state
#print axioms rest_actual_zero_factor_from_finite_zeroth_bound
end
end EMClassification.Tod3.RestHarmonic
