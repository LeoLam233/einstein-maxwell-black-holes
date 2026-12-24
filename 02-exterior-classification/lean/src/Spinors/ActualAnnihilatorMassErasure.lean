import integration_tod3.SpinRegularization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact terminal erasure in C30R L5047–49 on a true compact
observation domain. The normalized squared amplitude is dominated
by the same physical |ξ| and has the stated pointwise limit.
Consequently the vanishing mass of the compact test subsequence
forces the original |ξ| to vanish on that domain. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinRegularization
open scoped Topology
noncomputable section

theorem physical_normalized_mass_bounds
    (U τ : ℝ) (hU : 0≤U) (hτ : 0<τ) :
    0≤U/(f U τ)^2 ∧ U/(f U τ)^2≤Real.sqrt U ∧
      Real.sqrt U-τ≤U/(f U τ)^2 := by
  have f₀ := sq_pos_of_pos (source_f_positive hU hτ)
  have F := source_regularization_bounds hU hτ
  have e : Real.sqrt U≤(f U τ)^2 := by
    rw [source_f_square]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg τ])
  have b₁ : U/(f U τ)^2≤Real.sqrt U := by
    apply (div_le_iff₀ f₀).mpr
    have P := mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg U)
    nlinarith only [P,Real.sq_sqrt hU]
  exact ⟨div_nonneg hU f₀.le,b₁,by linarith only [F.2.2.2.2,e]⟩

def actualCutoffNormalizedMass {X : Type*} (m : X→ℝ)
    (χ τ : ℕ→X→ℝ) (n : ℕ) (x : X) : ℝ :=
  ((χ n x)^4*(m x)^2)/(f ((χ n x)^4*(m x)^2) (τ n x))^2

theorem actual_cutoffNormalizedMass_price {X : Type*} (m : X→ℝ) (χ τ : ℕ→X→ℝ)
    (m₀ : ∀ x,0≤m x) (χ₀ : ∀ n x,|χ n x|≤1) (τ₀ : ∀ n x,0<τ n x)
    (n : ℕ) (x : X) :
    0≤actualCutoffNormalizedMass m χ τ n x ∧ actualCutoffNormalizedMass m χ τ n x≤m x := by
  let U := (χ n x)^4*(m x)^2
  have w : 0≤U := by dsimp [U]; positivity
  have h := physical_normalized_mass_bounds U (τ n x) w (τ₀ n x)
  have r : Real.sqrt U=(χ n x)^2*m x := by
    unfold U
    rw [show (χ n x)^4*(m x)^2=((χ n x)^2*m x)^2 by ring,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) (m₀ x))]
  have q : (χ n x)^2≤1 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (χ₀ n x) 2
  refine ⟨h.1,h.2.1.trans ?_⟩
  rw [r]
  exact (mul_le_mul_of_nonneg_right q (m₀ x)).trans_eq (one_mul _)

theorem actual_cutoffNormalizedMass_pointwise {X : Type*} (m : X→ℝ) (χ τ : ℕ→X→ℝ)
    (m₀ : ∀ x,0≤m x) (χ₀ : ∀ n x,|χ n x|≤1) (τ₀ : ∀ n x,0<τ n x)
    (x : X) (hχ : ∀ᶠ n in atTop,χ n x=1)
    (hτ : Tendsto (fun n=>τ n x) atTop (𝓝 0)) :
    Tendsto (fun n=>actualCutoffNormalizedMass m χ τ n x) atTop (𝓝 (m x)) := by
  have L : Tendsto (fun n=>m x-τ n x) atTop (𝓝 (m x)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=m x) (f:=atTop)).sub hτ
  have lower : ∀ᶠ n in atTop,m x-τ n x≤actualCutoffNormalizedMass m χ τ n x := hχ.mono
    (fun n hn=>by
      unfold actualCutoffNormalizedMass
      rw [hn,one_pow,one_mul]
      have K := (physical_normalized_mass_bounds ((m x)^2) (τ n x) (sq_nonneg _) (τ₀ n x)).2.2
      simpa only [Real.sqrt_sq (m₀ x)] using K)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds lower
    (Eventually.of_forall (fun n=>(actual_cutoffNormalizedMass_price m χ τ m₀ χ₀ τ₀ n x).2))

theorem actual_annihilator_mass_erasure
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (m : X→ℝ)
    (χ τ : ℕ→X→ℝ) (m₀ : ∀ x,0≤m x) (χ₀ : ∀ n x,|χ n x|≤1)
    (τ₀ : ∀ n x,0<τ n x)
    (mI : Integrable m μ) (qM : ∀ n,AEStronglyMeasurable (actualCutoffNormalizedMass m χ τ n) μ)
    (hc : ∀ᵐ x ∂μ,∀ᶠ n in atTop,χ n x=1)
    (ht : ∀ᵐ x ∂μ,Tendsto (fun n=>τ n x) atTop (𝓝 0))
    (sel : ℕ→ℕ) (subseq : StrictMono sel)
    (small : Tendsto (fun n=>∫ x,actualCutoffNormalizedMass m χ τ (sel n) x ∂μ) atTop (𝓝 0)) :
    m =ᵐ[μ] 0 := by
  have pp : ∀ᵐ x ∂μ,Tendsto (fun n=>actualCutoffNormalizedMass m χ τ n x) atTop (𝓝 (m x)) := by
    filter_upwards [hc,ht] with x h₁ h₂
    exact actual_cutoffNormalizedMass_pointwise m χ τ m₀ χ₀ τ₀ x h₁ h₂
  have dom (n : ℕ) : ∀ᵐ x ∂μ,‖actualCutoffNormalizedMass m χ τ n x‖≤m x := by
    apply ae_of_all
    intro x
    obtain ⟨a,b⟩ := actual_cutoffNormalizedMass_price m χ τ m₀ χ₀ τ₀ n x
    rwa [Real.norm_eq_abs,abs_of_nonneg a]
  have T := tendsto_integral_of_dominated_convergence m qM mI dom pp
  have E := tendsto_nhds_unique (T.comp subseq.tendsto_atTop) small
  exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ m₀) mI).mp E

#print axioms physical_normalized_mass_bounds
#print axioms actual_annihilator_mass_erasure
end
end EMClassification.Tod3.SpinWeak
