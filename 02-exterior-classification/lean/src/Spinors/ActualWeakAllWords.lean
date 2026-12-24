import integration_tod3.SpinActualWeakConnectionIteration

/-! The same weak spinor produces all ordered coordinate derivatives,
still integrable and compactly supported. This uses a genuine
recursion on the original finite frame rows, not a postulated tower
of distributional derivatives. -/
namespace EMClassification.Tod3.SpinWeak
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {α ι : Type*} [Fintype ι]

def connectionWordCoefficients (axes : α→E) (A : α→ι→ι→E→ℝ) (p : ι→E→ℝ) :
    List α→ι→E→ℝ
  | [] => p
  | k::v => connectionTestStep (axes k) (A k) (connectionWordCoefficients axes A p v)

theorem connectionWordCoefficients_smooth_compact
    {K : Set E} (hK : IsClosed K)
    (axes : α→E) (A : α→ι→ι→E→ℝ) (p : ι→E→ℝ) (w : List α)
    (hA : ∀ a i j,ContDiff ℝ ∞ (A a i j))
    (hp : ∀ i,ContDiff ℝ ∞ (p i) ∧ tsupport (p i)⊆K) :
    ∀ i,ContDiff ℝ ∞ (connectionWordCoefficients axes A p w i) ∧
      tsupport (connectionWordCoefficients axes A p w i)⊆K := by
  induction w with
  | nil => exact hp
  | cons k w ih =>
    exact fun i=>compact_connectionTestStep hK (axes k) (A k) (connectionWordCoefficients axes A p w) i
      (hA k) ih

omit [NormedSpace ℝ E] in
theorem frameSpinRead_compact
    {K : Set E} (hK : IsCompact K) (u p : ι→E→ℝ) (hp : ∀ j,tsupport (p j)⊆K) :
    HasCompactSupport (frameSpinRead u p) := by
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
  intro x hx
  by_contra h
  have q (i : ι) : p i x=0 :=
    image_eq_zero_of_notMem_tsupport (fun z=>h (hp i z))
  exact hx (by simp [frameSpinRead,q])

variable [MeasurableSpace E] [BorelSpace E]

theorem actual_connection_all_word_derivatives
    {μ : Measure E} {Ω : Opens E} {K : Set E} (hK : IsCompact K) (KΩ : K⊆Ω)
    (axes : α→E) (A : α→ι→ι→E→ℝ) (u p : ι→E→ℝ)
    (hU : ∀ i,LocallyIntegrableOn (u i) Ω μ)
    (hR : ∀ k i,LocallyIntegrableOn (fun x=>∑ j,A k i j x*u j x) Ω μ)
    (hA : ∀ k i j,ContDiff ℝ ∞ (A k i j))
    (hp : ∀ i,ContDiff ℝ ∞ (p i) ∧ tsupport (p i)⊆K)
    (D : ∀ k i,TestedWeakDerivative μ Ω (axes k) (u i) (fun x=>∑ j,A k i j x*u j x)) :
    let U := fun w=>frameSpinRead u (connectionWordCoefficients axes A p w)
    (∀ w,Integrable (U w) μ ∧ HasCompactSupport (U w)) ∧
      (∀ k w,TestedWeakDerivative μ ⊤ (axes k) (U w) (U (k::w))) := by
  have S := fun w=>connectionWordCoefficients_smooth_compact hK.isClosed axes A p w hA hp
  have T (w : List α) : Integrable (frameSpinRead u (connectionWordCoefficients axes A p w)) μ := by
    classical
    let q := connectionWordCoefficients axes A p w
    have I (i : ι) : Integrable (fun x=>q i x*u i x) μ :=
      (compact_supported_testOn hK KΩ (S w i).1 (S w i).2).integrable_mul (hU i)
    have J (Z : Finset ι) : Integrable (fun x=>∑ i∈Z,q i x*u i x) μ := by
      induction Z using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact integrable_zero _ _ _
      | @insert i Z hi IH =>
        have e : (fun x=>∑ j∈insert i Z,q j x*u j x) =
            (fun x=>q i x*u i x)+(fun x=>∑ j∈Z,q j x*u j x) := by
          funext x
          change (∑ j∈insert i Z,q j x*u j x)=q i x*u i x+∑ j∈Z,q j x*u j x
          rw [Finset.sum_insert hi]
        rw [e]
        exact (I i).add IH
    exact J Finset.univ
  exact ⟨(fun w=>⟨T w,frameSpinRead_compact hK _ _ (fun i=>(S w i).2)⟩),
    fun k w=>(tested_connection_step hK KΩ (axes k) u _ (A k) hU (hR k) (S w) (D k)).2.2⟩

#print axioms frameSpinRead_compact
#print axioms actual_connection_all_word_derivatives
end
end EMClassification.Tod3.SpinWeak

