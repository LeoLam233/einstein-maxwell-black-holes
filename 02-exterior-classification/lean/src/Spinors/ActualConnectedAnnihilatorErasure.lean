import integration_tod3.SpinActualCompactGrowingDecision
import integration_tod3.SpinActualAnnihilatorMassErasure

/-! C30R L5047–49 with the actual regularized field and the same
compact-test subsequence. The real cutoff amplitude is constructed
here; the connected-core conclusion yields its own mass erasure. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory SpinWeak
open scoped Topology ENNReal
noncomputable section

def actualCutoffAmplitude {X : Type*} (m : X→ℝ) (χ τ : ℕ→X→ℝ) (n : ℕ) (x : X) : ℝ :=
  Real.sqrt (actualCutoffNormalizedMass m χ τ n x)

def actualCoreNormalizedCutoff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : X→ℝ) (χ τ : ℕ→X→ℝ) (n : ℕ) (x : X) : ℝ :=
  actualCutoffAmplitude m χ τ n x/(1+actualScalarL2Size μ (actualCutoffAmplitude m χ τ n))

theorem actual_scalar_L2Size_div {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X→ℝ) {c : ℝ} (c₀ : 0<c) :
    actualScalarL2Size μ (fun y=>p y/c)=actualScalarL2Size μ p/c := by
  unfold actualScalarL2Size
  simp_rw [div_pow]
  rw [integral_div,Real.sqrt_div (integral_nonneg (μ:=μ) (fun y=>sq_nonneg (p y))),
    Real.sqrt_sq c₀.le]

theorem actual_connected_core_annihilator_erasure
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] (m : X→ℝ) (χ τ : ℕ→X→ℝ)
    (m₀ : ∀ y,0≤m y) (χ₀ : ∀ n y,|χ n y|≤1) (τ₀ : ∀ n y,0<τ n y)
    (mI : Integrable m μ) (qM : ∀ n,AEStronglyMeasurable (actualCutoffNormalizedMass m χ τ n) μ)
    (hc : ∀ᵐ y ∂μ,∀ᶠ n in atTop,χ n y=1)
    (ht : ∀ᵐ y ∂μ,Tendsto (fun n=>τ n y) atTop (𝓝 0))
    (A : Set X) (Ao : IsOpen A) (Ane : A.Nonempty)
    (A0 : Tendsto (fun n=>∫ y in A,actualCutoffNormalizedMass m χ τ n y ∂μ) atTop (𝓝 0))
    (j : ℕ→ℕ) (j₀ : StrictMono j) (q : X→ℝ) (hq : MemLp q 2 μ) (cq : Continuous q)
    (charts : ∀ x,Nonempty (ActualParallelSpinChart (fun y=>q y^2) x))
    (lim : Tendsto (fun n=>∫ y,(actualCoreNormalizedCutoff μ m χ τ (j n) y-q y)^2 ∂μ)
      atTop (𝓝 0)) : m=ᵐ[μ] 0 := by
  let z := actualCutoffAmplitude m χ τ
  let u := actualCoreNormalizedCutoff μ m χ τ
  let x := fun n=>actualScalarL2Size μ (z n)
  have zsq (n : ℕ) (y : X) : (z n y)^2=actualCutoffNormalizedMass m χ τ n y :=
    Real.sq_sqrt (actual_cutoffNormalizedMass_price m χ τ m₀ χ₀ τ₀ n y).1
  have zL (n : ℕ) : MemLp (z n) 2 μ := by
    have zm : AEStronglyMeasurable (z n) μ := Real.continuous_sqrt.comp_aestronglyMeasurable (qM n)
    refine (memLp_two_iff_integrable_sq_norm zm).2 ?_
    have hh := mI.mono' (qM n) (ae_of_all μ (fun y=>by
      obtain ⟨P,Q⟩ := actual_cutoffNormalizedMass_price m χ τ m₀ χ₀ τ₀ n y
      exact (Real.norm_of_nonneg P).trans_le Q))
    simpa only [Real.norm_eq_abs,sq_abs,zsq] using hh
  have xn (n : ℕ) : 0≤x n := Real.sqrt_nonneg _
  have uL (n : ℕ) : MemLp (u n) 2 μ := by
    convert (zL n).const_smul ((1+x n)⁻¹) using 1
    funext y
    change z n y/(1+x n)=(1+x n)⁻¹*z n y
    ring
  have norm (n : ℕ) : actualScalarL2Size μ (u n)=x n/(1+x n) :=
    actual_scalar_L2Size_div μ (z n) (by linarith only [xn n])
  have al : Tendsto (fun n=>∫ y in A,z (j n) y^2 ∂μ) atTop (𝓝 0) := by
    have H := A0.comp j₀.tendsto_atTop
    change Tendsto (fun n=>∫ y in A,actualCutoffNormalizedMass m χ τ (j n) y ∂μ) atTop (𝓝 0) at H
    simpa only [zsq] using H
  have S := actual_compact_parallel_erases_core (u:=u ∘ j) (z:=z ∘ j)
    (fun n=>uL (j n)) hq cq charts lim A Ao Ane
    (fun n=>(zL (j n)).mono_measure Measure.restrict_le_self) al (x ∘ j)
    (fun n=>xn (j n)) (fun n=>norm (j n)) (fun _ _=>rfl)
  have P := S.1.pow 2
  have xx (n : ℕ) : (x (j n))^2=∫ y,actualCutoffNormalizedMass m χ τ (j n) y ∂μ := by
    change (Real.sqrt (∫ y,z (j n) y^2 ∂μ))^2=_
    rw [Real.sq_sqrt (integral_nonneg (fun y=>sq_nonneg (z (j n) y))),show
      (fun y=>z (j n) y^2)=(fun y=>actualCutoffNormalizedMass m χ τ (j n) y) from funext (zsq (j n))]
  have Z : Tendsto (fun n=>∫ y,actualCutoffNormalizedMass m χ τ (j n) y ∂μ) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,xx,zero_pow (by decide : (2:ℕ)≠0)] using P
  exact actual_annihilator_mass_erasure m χ τ m₀ χ₀ τ₀ mI qM hc ht j j₀ Z

#print axioms actual_scalar_L2Size_div
#print axioms actual_connected_core_annihilator_erasure
end
end EMClassification.Tod3.SpinClifford
