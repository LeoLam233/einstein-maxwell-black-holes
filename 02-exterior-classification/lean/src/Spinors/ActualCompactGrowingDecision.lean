import integration_tod3.SpinActualCoreL2Mass
import integration_tod3.SpinActualParallelSpinChart

/-! C30R L5004–13. The compact versus growing distinction on the
actual connected region is consumed from the original annulus,
the same normalized sequence, and the actual parallel limit. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem actual_scalar_strong_L2_restrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (A : Set X) {u : ℕ→X→ℝ} {q : X→ℝ}
    (hu : ∀ n,MemLp (u n) 2 μ) (hq : MemLp q 2 μ)
    (lim : Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>actualScalarL2Size (μ.restrict A) (u n)) atTop
      (𝓝 (actualScalarL2Size (μ.restrict A) q)) := by
  refine actual_scalar_strong_L2_masses
    (fun n=>(hu n).mono_measure Measure.restrict_le_self)
    (hq.mono_measure Measure.restrict_le_self) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n=>integral_nonneg (fun x=>sq_nonneg (u n x-q x))) ?_
  refine Eventually.of_forall fun n=>setIntegral_le_integral ?_
    (ae_of_all μ (fun x=>sq_nonneg (u n x-q x)))
  have K := (hu n).sub hq
  simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm K.aestronglyMeasurable).mp K

theorem actual_growing_parallel_positive_on_core {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] [MeasurableSpace X]
    {μ : Measure X} {u : ℕ→X→ℝ} {q : X→ℝ} (hu : ∀ n,MemLp (u n) 2 μ)
    (hq : MemLp q 2 μ) (q₀ : ∀ y,0≤q y) (cq : Continuous q)
    (charts : ∀ x,Nonempty (ActualParallelSpinChart (fun y=>q y^2) x))
    (lim : Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂μ) atTop (𝓝 0))
    (x : ℕ→ℝ) (read : ∀ n,actualScalarL2Size μ (u n)=x n/(1+x n))
    {c : ℝ} (cp : 0<c) (g : ∀ᶠ n in atTop,c≤x n) : ∀ y,0<q y := by
  have L : Tendsto (fun n=>x n/(1+x n)) atTop (𝓝 (actualScalarL2Size μ q)) := by
    simpa only [read] using actual_scalar_strong_L2_masses hu hq lim
  have P := actual_growing_normalized_lower cp g L
  rcases actual_parallel_same_bundle_amplitude_alternative (fun y=>q y^2) (cq.pow 2) charts with z|pos
  · have E : (fun y=>q y^2)=0 := funext z
    rw [actualScalarL2Size,E] at P
    change 0<Real.sqrt (∫ _ : X,(0:ℝ) ∂μ) at P
    simp at P
  · intro y
    exact lt_of_le_of_ne (q₀ y) (Ne.symm fun e=> (pos y).ne' (by rw [e,zero_pow (by decide)]))

theorem actual_compact_parallel_erases_core {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    {u z : ℕ→X→ℝ} {q : X→ℝ} (hu : ∀ n,MemLp (u n) 2 μ)
    (hq : MemLp q 2 μ) (cq : Continuous q)
    (charts : ∀ x,Nonempty (ActualParallelSpinChart (fun y=>q y^2) x))
    (lim : Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂μ) atTop (𝓝 0))
    (A : Set X) (Ao : IsOpen A) (Ane : A.Nonempty)
    (zL : ∀ n,MemLp (z n) 2 (μ.restrict A))
    (A0 : Tendsto (fun n=>∫ y in A,z n y^2 ∂μ) atTop (𝓝 0))
    (x : ℕ→ℝ) (x₀ : ∀ n,0≤x n)
    (read : ∀ n,actualScalarL2Size μ (u n)=x n/(1+x n))
    (normalize : ∀ n y,u n y=z n y/(1+x n)) :
    Tendsto x atTop (𝓝 0) ∧ ∀ y,q y=0 := by
  have I {ν : Measure X} {a : X→ℝ} (h : MemLp a 2 ν) : Integrable (fun y=>a y^2) ν := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have P (n : ℕ) : (∫ y in A,u n y^2 ∂μ)≤∫ y in A,z n y^2 ∂μ := by
    apply integral_mono (I ((hu n).mono_measure Measure.restrict_le_self)) (I (zL n))
    intro y
    change u n y^2≤z n y^2
    rw [normalize,div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [x₀ n] : 0<1+x n))).2
    have Q : 1≤(1+x n)^2 := by
      nlinarith only [x₀ n,sq_nonneg (x n)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Q (sq_nonneg (z n y))
  have a0 : Tendsto (fun n=>∫ y in A,u n y^2 ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds A0
      (Eventually.of_forall fun n=>integral_nonneg (fun y=>sq_nonneg (u n y))) (Eventually.of_forall P)
  have ar : Tendsto (fun n=>actualScalarL2Size (μ.restrict A) (u n)) atTop (𝓝 0) := by
    have H := Real.continuous_sqrt.continuousAt.tendsto.comp a0
    change Tendsto (fun n=>actualScalarL2Size (μ.restrict A) (u n)) atTop (𝓝 (Real.sqrt 0)) at H
    simpa only [Real.sqrt_zero] using H
  have Pq := tendsto_nhds_unique (actual_scalar_strong_L2_restrict A hu hq lim) ar
  have qi := I (hq.mono_measure (Measure.restrict_le_self (s:=A)))
  have qint : (∫ y in A,q y^2 ∂μ)=0 := by
    change Real.sqrt (∫ y in A,q y^2 ∂μ)=0 at Pq
    nlinarith only [Real.sq_sqrt (integral_nonneg (μ:=μ.restrict A) fun y=>sq_nonneg (q y)),Pq]
  have ae : (fun y=>q y^2)=ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun y=>sq_nonneg (q y))) qi).mp qint
  have eqA : EqOn (fun y=>q y^2) 0 A :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq ae Ao (cq.pow 2).continuousOn continuous_const.continuousOn
  have Q : ∀ y,q y^2=0 := by
    rcases actual_parallel_same_bundle_amplitude_alternative (fun y=>q y^2) (cq.pow 2) charts with Z|P
    · exact Z
    · obtain ⟨y,hy⟩ := Ane
      exact False.elim ((P y).ne' (eqA hy))
  have E : ∀ y,q y=0 := fun y=>by
    by_contra hy
    exact (pow_ne_zero 2 hy) (Q y)
  have S : actualScalarL2Size μ q=0 := by
    have F : (fun y=>q y^2)=0 := funext Q
    rw [actualScalarL2Size,F]
    change Real.sqrt (∫ _ : X,(0:ℝ) ∂μ)=0
    simp
  have H := actual_scalar_strong_L2_masses hu hq lim
  rw [S] at H
  exact ⟨actual_compact_unnormalize x₀ (by simpa only [read] using H),E⟩

#print axioms actual_scalar_strong_L2_restrict
#print axioms actual_growing_parallel_positive_on_core
#print axioms actual_compact_parallel_erases_core
end
end EMClassification.Tod3.SpinClifford
