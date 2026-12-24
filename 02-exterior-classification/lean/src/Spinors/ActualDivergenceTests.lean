import integration_tod3.SpinActualDivergenceCutoff

/-! Test support and the exact first-order source slots of the
divergence-form cutoff commutator. The order-one source is kept
in divergence form for the original H⁻¹ variational solve. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory TopologicalSpace SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

theorem SmoothLocalTest.add_real {Ω : Opens CubePoint} {p q : CubePoint→ℝ}
    (hp : SmoothLocalTest Ω p) (hq : SmoothLocalTest Ω q) :
    SmoothLocalTest Ω (fun x=>p x+q x) := by
  refine ⟨hp.1.add hq.1,hp.2.1.add hq.2.1,?_⟩
  have inc : tsupport (fun x=>p x+q x)⊆tsupport p∪tsupport q := by
    apply closure_minimal _ ((isClosed_tsupport p).union (isClosed_tsupport q))
    intro x H
    by_contra hh
    have ep : p x=0 := image_eq_zero_of_notMem_tsupport (fun hx=>hh (Or.inl hx))
    have eq : q x=0 := image_eq_zero_of_notMem_tsupport (fun hx=>hh (Or.inr hx))
    exact H (by change p x+q x=0; rw [ep,eq,zero_add])
  exact inc.trans (union_subset hp.2.2 hq.2.2)

theorem local_test_sum {ι : Type*} (S : Finset ι) {Ω : Opens CubePoint} (f : ι→CubePoint→ℝ)
    (h : ∀ i∈S,SmoothLocalTest Ω (f i)) :
    SmoothLocalTest Ω (fun x=>∑ i∈S,f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have Z : HasCompactSupport (0 : CubePoint→ℝ) := by
        change IsCompact (tsupport (0 : CubePoint→ℝ))
        rw [tsupport_zero]
        exact isCompact_empty
      exact ⟨contDiff_const,Z,by simp⟩
  | @insert i S hi IH =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i S)).add_real (IH (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem chart_divergence_test {Ω : Opens CubePoint} (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) {χ : CubePoint→ℝ} (hχ : SmoothLocalTest Ω χ) :
    SmoothLocalTest Ω (chartDivergenceScalar A χ) := by
  apply local_test_sum Finset.univ
  intro i _
  apply local_test_sum Finset.univ
  intro j _
  exact (((hχ.directional (cubeCoordinate j)).mul_left (hA i j)).directional (cubeCoordinate i))

theorem chart_divergence_cross_test {Ω : Opens CubePoint} (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) {χ p : CubePoint→ℝ}
    (hχ : SmoothLocalTest Ω χ) (hp : ContDiff ℝ ∞ p) :
    SmoothLocalTest Ω (chartDivergenceCross A χ p) := by
  apply local_test_sum Finset.univ
  intro i _
  apply local_test_sum Finset.univ
  intro j _
  have d (k : Fin 3) := smooth_chartDirectional hp (cubeCoordinate k)
  have A₁ := (hχ.directional (cubeCoordinate i)).mul_right ((hA i j).mul (d j))
  have B₁ := (hχ.directional (cubeCoordinate j)).mul_left ((d i).mul (hA i j))
  apply A₁.add_real
  simpa only [mul_assoc] using B₁

def chartCutoffFluxWeight (A : Fin 3→Fin 3→CubePoint→ℝ) (χ : CubePoint→ℝ)
    (i : Fin 3) (x : CubePoint) : ℝ :=
  ∑ j,(A i j x+A j i x)*chartDirectional (cubeCoordinate j) χ x

theorem chart_cutoffFluxWeight_test {Ω : Opens CubePoint} (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) {χ : CubePoint→ℝ} (hχ : SmoothLocalTest Ω χ) (i : Fin 3) :
    SmoothLocalTest Ω (chartCutoffFluxWeight A χ i) := by
  apply local_test_sum Finset.univ
  intro j _
  exact (hχ.directional (cubeCoordinate j)).mul_left ((hA i j).add (hA j i))

theorem chart_divergence_cross_flux (A : Fin 3→Fin 3→CubePoint→ℝ) (χ p : CubePoint→ℝ) (x : CubePoint) :
    chartDivergenceCross A χ p x=
      ∑ i,chartCutoffFluxWeight A χ i x*chartDirectional (cubeCoordinate i) p x := by
  let D := fun j=>chartDirectional (cubeCoordinate j) χ x
  let Q := fun i=>chartDirectional (cubeCoordinate i) p x
  change (∑ i,∑ j,(D i*(A i j x*Q j)+Q i*(A i j x*D j)))=
    ∑ i,(∑ j,(A i j x+A j i x)*D j)*Q i
  simp only [Finset.sum_add_distrib,Finset.sum_mul,add_mul]
  rw [Finset.sum_comm (f:=fun i j=>D i*(A i j x*Q j))]
  have E₁ : (∑ i,∑ j,D j*(A j i x*Q i))=(∑ i,∑ j,A j i x*D j*Q i) :=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  have E₂ : (∑ i,∑ j,Q i*(A i j x*D j))=(∑ i,∑ j,A i j x*D j*Q i) :=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [E₁,E₂,add_comm]

#print axioms chart_divergence_test
#print axioms chart_divergence_cross_flux
end
end EMClassification.Tod3.SpinWeak
