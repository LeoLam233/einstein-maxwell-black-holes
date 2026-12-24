import integration_tod3.SpinActualOuterScaledMetricFrameBounds

/-! Weak actual outer data needed for the compact annihilator:
bounded radial tangent, bounded dP₂/N, and small db,dC divided
by the same N, all in the same physical orthonormal frame. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_spin_outer_matrix_tendsto_identity_has_two_bound
    {X : Type*} {l : Filter X} (h : X→Matrix Ix3 Ix3 ℝ) (H : Tendsto h l (𝓝 1)) :
    ∀ᶠ x in l,∀ i j,|h x i j|≤2 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  have o : |(1:Matrix Ix3 Ix3 ℝ) i j|<2 := by
    by_cases q:i=j <;> simp [Matrix.one_apply,q]
  have L : Tendsto (fun x=>|h x i j|) l (𝓝 |(1:Matrix Ix3 Ix3 ℝ) i j|) :=
    continuous_abs.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp H) i)) j)
  exact L.eventually_le_const o

theorem actual_spin_outer_native_covector_bounded_by_cartesian_rows
    {X : Type*} {l : Filter X} (h : X→Matrix Ix3 Ix3 ℝ) (r N : X→ℝ)
    (d : X→V3) (B : ℝ) (B₀ : 0≤B)
    (metric : ∀ᶠ x in l,0<r x ∧ IsUnit (h x).det ∧ (∀ i j,h x i j=h x j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (h x) v))
    (H : Tendsto (fun x=>r x^2 • h x) l (𝓝 1)) (L : Tendsto (fun x=>r x/N x) l (𝓝 1))
    (dB : ∀ᶠ x in l,∀ i,|d x i|≤B) :
    ∀ᶠ x in l,sq3 ((N x)⁻¹ • ((actualSpinFrame (h x)).transpose.mulVec (d x)))≤72*B^2 := by
  have I := actual_spin_outer_matrix_tendsto_identity_has_two_bound _
    (actual_spin_outer_scaled_inverse_tends_identity _ H)
  have P := (continuous_abs.continuousAt.tendsto.comp L)
  simp only [abs_one] at P
  filter_upwards [metric,I,dB,P.eventually_le_const (by norm_num : (1:ℝ)<2)] with x hx hI hD hL
  rw [actual_spin_outer_normalized_native_covector_same_scaled_metric _ _ _ _ hx.1.ne' hx.2.1 hx.2.2.1 hx.2.2.2]
  have BD (i : Ix3) : |((r x/N x) • d x) i|≤2*B := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul hL (hD i) (abs_nonneg _) (by norm_num)
  exact ((le_abs_self _).trans
    (actual_spin_outer_bounded_cartesian_physical_quadratic _ _ 2 (2*B) (by norm_num) (by positivity)
      hI BD)).trans_eq (by ring)

theorem actual_spin_outer_native_covector_small_from_same_cartesian_rows
    {X : Type*} {l : Filter X} (h : X→Matrix Ix3 Ix3 ℝ) (r N : X→ℝ) (d : X→V3)
    (metric : ∀ᶠ x in l,0<r x ∧ IsUnit (h x).det ∧ (∀ i j,h x i j=h x j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (h x) v))
    (H : Tendsto (fun x=>r x^2 • h x) l (𝓝 1)) (L : Tendsto (fun x=>r x/N x) l (𝓝 1))
    (d₀ : Tendsto d l (𝓝 0)) :
    Tendsto (fun x=>sq3 ((N x)⁻¹ • ((actualSpinFrame (h x)).transpose.mulVec (d x)))) l (𝓝 0) := by
  let g := fun x=>(r x^2 • h x)⁻¹
  let D := fun x=>(r x/N x) • d x
  have K : Tendsto g l (𝓝 1) := actual_spin_outer_scaled_inverse_tends_identity _ H
  have DD : Tendsto D l (𝓝 0) := by simpa only [smul_zero] using L.smul d₀
  have C : Continuous (fun p : Matrix Ix3 Ix3 ℝ×V3=>spinPhysicalQuadratic p.1 p.2) := by
    unfold spinPhysicalQuadratic
    fun_prop
  have T := C.continuousAt.tendsto.comp (K.prodMk_nhds DD)
  have Z : spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) (0:V3)=0 := by simp [spinPhysicalQuadratic]
  change Tendsto (fun x=>spinPhysicalQuadratic (g x) (D x)) l
    (𝓝 (spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) (0:V3))) at T
  rw [Z] at T
  apply T.congr'
  filter_upwards [metric] with x hx
  exact (actual_spin_outer_normalized_native_covector_same_scaled_metric _ _ _ _
    hx.1.ne' hx.2.1 hx.2.2.1 hx.2.2.2).symm

theorem actual_spin_outer_unit_ray_native_tangent_bounded
    {X : Type*} {l : Filter X} (h : X→Matrix Ix3 Ix3 ℝ) (r : X→ℝ) (θ : X→V3)
    (metric : ∀ᶠ x in l,(∀ i j,h x i j=h x j i) ∧
      (∀ v : V3,v≠0→0<spinPhysicalQuadratic (h x) v))
    (H : Tendsto (fun x=>r x^2 • h x) l (𝓝 1))
    (θ₁ : ∀ᶠ x in l,∀ i,|θ x i|≤1) :
    ∀ᶠ x in l,sq3 ((actualSpinCoframe (h x)).mulVec ((r x) • θ x))≤18 := by
  have g := actual_spin_outer_matrix_tendsto_identity_has_two_bound _ H
  filter_upwards [metric,g,θ₁] with x hx G θb
  rw [actual_spin_physical_frame_norm_same_metric _ _ hx.1 hx.2]
  have E : spinPhysicalQuadratic (h x) (r x • θ x)=spinPhysicalQuadratic (r x^2 • h x) (θ x) := by
    unfold spinPhysicalQuadratic
    simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  rw [E]
  exact ((le_abs_self _).trans
    (actual_spin_outer_bounded_cartesian_physical_quadratic _ _ 2 1 (by norm_num) (by norm_num)
      G θb)).trans_eq (by norm_num)

#print axioms actual_spin_outer_matrix_tendsto_identity_has_two_bound
#print axioms actual_spin_outer_native_covector_bounded_by_cartesian_rows
#print axioms actual_spin_outer_native_covector_small_from_same_cartesian_rows
#print axioms actual_spin_outer_unit_ray_native_tangent_bounded
end
end EMClassification.Tod3.SpinEnd