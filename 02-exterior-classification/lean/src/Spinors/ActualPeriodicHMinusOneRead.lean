import integration_tod3.SpinActualWeakDivergenceLocalization

/-! The one-cell H⁻¹ balance for the true compactly localized
annihilator. A periodic continuation of the elliptic matrix which
has the same germ on the support gives exactly the same tested
equation on the actual product cell. Its zeroth-order load is
mean zero, by the original constant test, rather than by a new
compatibility hypothesis. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_chart_divergence_eq_on_chart
    {W : Opens CubePoint} (A B : Fin 3→Fin 3→CubePoint→ℝ)
    (same : ∀ i j,EqOn (A i j) (B i j) W) (p : CubePoint→ℝ) :
    EqOn (chartDivergenceScalar A p) (chartDivergenceScalar B p) W := by
  intro x hx
  have J : ∀ᶠ y in 𝓝 x,y∈W := W.isOpen.mem_nhds hx
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have E : (fun y=>A i j y*chartDirectional (cubeCoordinate j) p y) =ᶠ[𝓝 x]
      (fun y=>B i j y*chartDirectional (cubeCoordinate j) p y) :=
    J.mono (fun y hy=>congrArg (·*chartDirectional (cubeCoordinate j) p y) (same i j hy))
  exact congrArg (fun L : CubePoint→L[ℝ] ℝ=>L (cubeCoordinate i)) E.fderiv_eq

theorem integral_restrict_of_actual_support {μ : Measure CubePoint} {P : Set CubePoint}
    {u : CubePoint→ℝ} (h : support u⊆P) :
    (∫ x,u x ∂μ.restrict P)=∫ x,u x ∂μ := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  exact ae_of_all _ (fun x hx=>by
    by_contra Q
    exact hx (h Q))

theorem actual_localized_divergence_support
    {Ω : Opens CubePoint} (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) (u f χ : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hχ : SmoothLocalTest Ω χ) :
    support (fun x=>χ x*u x)⊆Ω ∧
      support (localizedScalarLoad A u f χ F)⊆Ω ∧
      ∀ i,support (localizedDivergenceLoad A u χ F i)⊆Ω := by
  have Z {p : CubePoint→ℝ} (hp : SmoothLocalTest Ω p) {x : CubePoint} (hx : x∉Ω) : p x=0 :=
    image_eq_zero_of_notMem_tsupport (fun Y=>hx (hp.2.2 Y))
  have q1 : support (fun x=>χ x*u x)⊆Ω := by
    intro x hx
    by_contra outside
    exact hx (by change χ x*u x=0; rw [Z hχ outside,zero_mul])
  have q2 : support (localizedScalarLoad A u f χ F)⊆Ω := by
    intro x hx
    by_contra outside
    have r (i : Fin 3) := Z (hχ.directional (cubeCoordinate i)) outside
    exact hx (by
      simp only [localizedScalarLoad,Z hχ outside,Z (chart_divergence_test A hA hχ) outside,r,
        zero_mul,Finset.sum_const_zero,zero_add,sub_zero])
  refine ⟨q1,q2,fun i x hx=>?_⟩
  by_contra outside
  exact hx (by
    simp only [localizedDivergenceLoad,Z hχ outside,Z (chart_cutoffFluxWeight_test A hA hχ i) outside,
      zero_mul,sub_zero])

theorem chart_directional_constant_real (v x : CubePoint) (c : ℝ) :
    chartDirectional v (fun _=>c) x=0 := by
  unfold chartDirectional
  rw [(hasFDerivAt_const c x).fderiv]
  rfl

theorem chart_divergence_constant_real (A : Fin 3→Fin 3→CubePoint→ℝ) (c : ℝ) (x : CubePoint) :
    chartDivergenceScalar A (fun _=>c) x=0 := by
  simp only [chartDivergenceScalar,chart_directional_constant_real,mul_zero,Finset.sum_const_zero]

theorem actual_localized_HMinusOne_period_cell
    {μ : Measure CubePoint} {W : Opens CubePoint} {Q : Set CubePoint} (WQ : (W : Set CubePoint)⊆Q)
    (A A' : Fin 3→Fin 3→CubePoint→ℝ) (same : ∀ i j,EqOn (A i j) (A' i j) W)
    (z f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (Sz : support z⊆W) (Sf : support f⊆W) (SF : ∀ i,support (F i)⊆W)
    (Eq : ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
       (∫ x,chartDivergenceScalar A p x*z x ∂μ)=∫ x,firstOrderTestLoad f F p x ∂μ) :
    (∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
      (∫ x,chartDivergenceScalar A' p x*z x ∂μ.restrict Q)=∫ x,firstOrderTestLoad f F p x ∂μ.restrict Q) ∧
    (∫ x,f x ∂μ.restrict Q)=0 := by
  have R (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) :
      (∫ x,chartDivergenceScalar A' p x*z x ∂μ.restrict Q)=∫ x,firstOrderTestLoad f F p x ∂μ.restrict Q := by
    have E : (fun x=>chartDivergenceScalar A' p x*z x)=(fun x=>chartDivergenceScalar A p x*z x) := by
      funext x
      by_cases hx : x∈W
      · exact congrArg (·*z x) ((actual_chart_divergence_eq_on_chart A A' same p hx).symm)
      · have zz : z x=0 := by by_contra H; exact hx (Sz H)
        change chartDivergenceScalar A' p x*z x=chartDivergenceScalar A p x*z x
        simp only [zz,mul_zero]
    have Z : support (fun x=>chartDivergenceScalar A p x*z x)⊆Q := by
      intro x hx
      apply WQ
      apply Sz
      intro Y
      exact hx (by change chartDivergenceScalar A p x*z x=0; rw [Y,mul_zero])
    have Fr : support (firstOrderTestLoad f F p)⊆Q := by
      intro x hx
      apply WQ
      by_contra H
      have u : f x=0 := by by_contra q; exact H (Sf q)
      have v (i : Fin 3) : F i x=0 := by by_contra q; exact H (SF i q)
      exact hx (by simp only [firstOrderTestLoad,u,v,mul_zero,Finset.sum_const_zero,zero_add])
    rw [E,integral_restrict_of_actual_support Z,integral_restrict_of_actual_support Fr,Eq p hp]
  refine ⟨R,?_⟩
  have W' := R (fun _=>1) contDiff_const
  simpa only [chart_divergence_constant_real,zero_mul,integral_zero,firstOrderTestLoad,one_mul,
    chart_directional_constant_real,Finset.sum_const_zero,add_zero] using W'.symm

#print axioms actual_localized_divergence_support
#print axioms actual_localized_HMinusOne_period_cell
end
end EMClassification.Tod3.SpinWeak
