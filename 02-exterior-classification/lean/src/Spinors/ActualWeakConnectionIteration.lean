import integration_tod3.SpinActualWeakDerivative

/-! The weak first-order spin connection really iterates. In a
finite real local frame, every coordinate word acts on a localized
spinor through compact smooth coefficients multiplying the same weak
spinor components. No weak derivative of an unlocalized boundary
trace is used. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {Ω : Opens E}

theorem tested_global_add {v : E} {f₁ f₂ g₁ g₂ : E→ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (h₁ : TestedWeakDerivative μ ⊤ v f₁ g₁) (h₂ : TestedWeakDerivative μ ⊤ v f₂ g₂) :
    TestedWeakDerivative μ ⊤ v (f₁+f₂) (g₁+g₂) := by
  intro p hp
  have dp := SmoothLocalTest.directional hp v
  have A := hp.integrable_mul (hg₁.locallyIntegrable.locallyIntegrableOn _)
  have B := hp.integrable_mul (hg₂.locallyIntegrable.locallyIntegrableOn _)
  have C := dp.integrable_mul (hf₁.locallyIntegrable.locallyIntegrableOn _)
  have D := dp.integrable_mul (hf₂.locallyIntegrable.locallyIntegrableOn _)
  simp only [Pi.add_apply,mul_add]
  rw [integral_add A B,integral_add C D,h₁ p hp,h₂ p hp]
  ring

theorem tested_global_finset_sum {ι : Type*} (K : Finset ι)
    {v : E} {f g : ι→E→ℝ}
    (hf : ∀ i∈K,Integrable (f i) μ) (hg : ∀ i∈K,Integrable (g i) μ)
    (h : ∀ i∈K,TestedWeakDerivative μ ⊤ v (f i) (g i)) :
    Integrable (∑ i∈K,f i) μ ∧ Integrable (∑ i∈K,g i) μ ∧
      TestedWeakDerivative μ ⊤ v (∑ i∈K,f i) (∑ i∈K,g i) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _,integrable_zero _ _ _,fun p _=>by
        simp only [Pi.zero_apply,mul_zero,integral_zero,neg_zero]⟩
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      have tail := ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
        (fun j hj=>hg j (Finset.mem_insert_of_mem hj))
        (fun j hj=>h j (Finset.mem_insert_of_mem hj))
      have hfi := hf i (Finset.mem_insert_self i s)
      have hgi := hg i (Finset.mem_insert_self i s)
      exact ⟨hfi.add tail.1,hgi.add tail.2.1,
        tested_global_add hfi tail.1 hgi tail.2.1 (h i (Finset.mem_insert_self i s)) tail.2.2⟩

def frameSpinRead {ι : Type*} [Fintype ι] (u p : ι→E→ℝ) (x : E) : ℝ :=
  ∑ i,p i x*u i x

def connectionTestStep {ι : Type*} [Fintype ι] (v : E) (A : ι→ι→E→ℝ) (p : ι→E→ℝ)
    (j : ι) (x : E) : ℝ :=
  chartDirectional v (p j) x+∑ i,p i x*A i j x

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_supported_testOn {K : Set E} {p : E→ℝ} (hK : IsCompact K) (KΩ : K⊆Ω)
    (hp : ContDiff ℝ ∞ p) (hps : tsupport p⊆K) : SmoothLocalTest Ω p :=
  ⟨hp,hK.of_isClosed_subset (isClosed_tsupport _) hps,hps.trans KΩ⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_connectionTestStep {ι : Type*} [Fintype ι] {K : Set E} (hK : IsClosed K)
    (v : E) (A : ι→ι→E→ℝ) (p : ι→E→ℝ) (j : ι)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (hp : ∀ i,ContDiff ℝ ∞ (p i) ∧ tsupport (p i)⊆K) :
    ContDiff ℝ ∞ (connectionTestStep v A p j) ∧ tsupport (connectionTestStep v A p j)⊆K := by
  classical
  have SM (T : Finset ι) : ContDiff ℝ ∞ (fun x=>∑ i∈T,p i x*A i j x) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiff_const : ContDiff ℝ ∞ (fun _ : E=>(0:ℝ)))
    | @insert i T hi IH => simpa only [Finset.sum_insert hi] using ((hp i).1.mul (hA i j)).add IH
  refine ⟨((hp j).1.fderiv_right (m:=∞) (by simp) |>.clm_apply contDiff_const).add (SM Finset.univ),?_⟩
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  have allZero (i : ι) : p i x=0 :=
    image_eq_zero_of_notMem_tsupport (fun hi=>h ((hp i).2 hi))
  have Dz : fderiv ℝ (p j) x=0 :=
    fderiv_of_notMem_tsupport ℝ (fun hx=>h ((hp j).2 hx))
  exact hx (by simp [connectionTestStep,chartDirectional,Dz,allZero])

set_option maxHeartbeats 1200000 in
theorem tested_connection_step {ι : Type*} [Fintype ι] {K : Set E} (hK : IsCompact K) (KΩ : K⊆Ω)
    (v : E) (u p : ι→E→ℝ) (A : ι→ι→E→ℝ)
    (hU : ∀ i,LocallyIntegrableOn (u i) Ω μ)
    (hR : ∀ i,LocallyIntegrableOn (fun x=>∑ j,A i j x*u j x) Ω μ)
    (hp : ∀ i,ContDiff ℝ ∞ (p i) ∧ tsupport (p i)⊆K)
    (D : ∀ i,TestedWeakDerivative μ Ω v (u i) (fun x=>∑ j,A i j x*u j x)) :
    Integrable (frameSpinRead u p) μ ∧
    Integrable (frameSpinRead u (connectionTestStep v A p)) μ ∧
    TestedWeakDerivative μ ⊤ v (frameSpinRead u p) (frameSpinRead u (connectionTestStep v A p)) := by
  let f := fun i x=>p i x*u i x
  let g := fun i x=>p i x*(∑ j,A i j x*u j x)+chartDirectional v (p i) x*u i x
  have P (i : ι) : Integrable (f i) μ ∧ Integrable (g i) μ ∧ TestedWeakDerivative μ ⊤ v (f i) (g i) :=
    tested_localized_weakDerivative v (hU i) (hR i)
      (compact_supported_testOn hK KΩ (hp i).1 (hp i).2) (D i)
  have W := tested_global_finset_sum Finset.univ
    (fun i _=>(P i).1) (fun i _=>(P i).2.1) (fun i _=>(P i).2.2)
  have q : (∑ i,g i)=frameSpinRead u (connectionTestStep v A p) := by
    funext x
    simp only [Finset.sum_apply, g,frameSpinRead,connectionTestStep,add_mul,
      Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j=>p i x*(A i j x*u j x))]
    simp only [mul_assoc]
    ring
  have r : (∑ i,f i)=frameSpinRead u p := by
    funext x
    simp only [Finset.sum_apply,f,frameSpinRead]
  rwa [r,q] at W

#print axioms tested_global_finset_sum
#print axioms compact_connectionTestStep
#print axioms tested_connection_step
end
end EMClassification.Tod3.SpinWeak

