import integration_tod3.SpinActualCompactGrowingDecision
import integration_tod3.SpinDefectVanish
import integration_tod3.PairedFluxDefectCoercion

/-! C30R Corollary rigidity at each actual finite connected core.
The growing normalization may diverge before rescaling. Nonzero
annular amplitude plus strong convergence on the whole core
suffice to erase the exact physical paired coefficients. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory PairedGeometry SpinClifford SpinRigidity EMClassification.PairedFlux
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_same_paired_defect_zero_erases_original_fields
    (S : ActualPairSlot) (d : defectQuadratic S=0) :
    S.K₂=0 ∧ S.E₁=0 ∧ S.B₁=0 ∧ S.c=0 ∧ S.magnetic=0 := by
  have k : 0≤S.K₂ := S.K_nonneg
  have a := norm_sq3_nonneg S.E₁
  have b := norm_sq3_nonneg S.B₁
  have c := norm_sq3_nonneg S.c
  unfold defectQuadratic at d
  have k0 : S.K₂=0 := by linarith only [d,k,a,b,c]
  have a0 : sq3 S.E₁=0 := by linarith only [d,k,a,b,c]
  have b0 : sq3 S.B₁=0 := by linarith only [d,k,a,b,c]
  have c0 : sq3 S.c=0 := by linarith only [d,k,a,b,c]
  have E0 (z : V3) (h : sq3 z=0) : z=0 := by
    funext i
    unfold sq3 dot3 at h
    have q0 := sq_nonneg (z 0)
    have q1 := sq_nonneg (z 1)
    have q2 := sq_nonneg (z 2)
    fin_cases i
    · change z 0=0
      exact sq_eq_zero_iff.mp (by nlinarith only [h,q0,q1,q2])
    · change z 1=0
      exact sq_eq_zero_iff.mp (by nlinarith only [h,q0,q1,q2])
    · change z 2=0
      exact sq_eq_zero_iff.mp (by nlinarith only [h,q0,q1,q2])
  have e0 := E0 S.E₁ a0
  have g0 := E0 S.B₁ b0
  have h0 := E0 S.c c0
  refine ⟨k0,e0,g0,h0,?_⟩
  rw [S.B_exact,e0,g0,h0]
  simp [qRaw]

theorem actual_growing_core_nonvanishing_erases_same_paired_geometry
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (S : X→ActualPairSlot)
    (Pc : Continuous (fun x=>defectQuadratic (S x)))
    (u : ℕ→X→ℝ) (q : X→ℝ) (uq : ∀ n,MemLp (u n) 2 μ)
    (qL : MemLp q 2 μ) (q₀ : ∀ x,0≤q x) (qc : Continuous q)
    (par : ∀ x,Nonempty (ActualParallelSpinChart (fun y=>q y^2) x))
    (strong : Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂μ) atTop (𝓝 0))
    (U : ℕ→ℝ) (read : ∀ n,actualScalarL2Size μ (u n)=U n/(1+U n))
    (γ : ℝ) (γ₀ : 0<γ) (large : ∀ᶠ n in atTop,γ≤U n)
    (defI : ∀ n,Integrable (fun x=>defectQuadratic (S x)*(u n x)^2) μ)
    (defL : Tendsto (fun n=>∫ x,defectQuadratic (S x)*(u n x)^2 ∂μ) atTop (𝓝 0)) :
    (∀ x,0<q x) ∧
    ∀ x,(S x).K₂=0 ∧ (S x).E₁=0 ∧ (S x).B₁=0 ∧ (S x).c=0 ∧ (S x).magnetic=0 := by
  have qpos := actual_growing_parallel_positive_on_core uq qL q₀ qc par strong U read γ₀ large
  have Pn (x : X) : 0≤defectQuadratic (S x) := by
    unfold defectQuadratic
    exact add_nonneg (add_nonneg (add_nonneg (S x).K_nonneg
      (norm_sq3_nonneg (S x).E₁)) (norm_sq3_nonneg (S x).B₁)) (norm_sq3_nonneg (S x).c)
  have J {w : X→ℝ} (h : MemLp w 2 μ) : Integrable (fun x=>w x^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have S0 := defect_zero_from_strong_amplitude Pc qc Pn qpos
    (fun _ h hn=>h.measure_pos _ hn) (J qL) (fun n=>by simpa only [Pi.sub_apply] using J ((uq n).sub qL)) defI strong defL
  exact ⟨qpos,fun x=>actual_same_paired_defect_zero_erases_original_fields (S x) (S0 x)⟩

#print axioms actual_same_paired_defect_zero_erases_original_fields
#print axioms actual_growing_core_nonvanishing_erases_same_paired_geometry
end
end EMClassification.Tod3.SpinEnd