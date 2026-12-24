import TOD4_S1_ACTUAL_TEMPORAL_SMOOTH_KERNEL_COMPACT_DERIVATIVE_R2
import TOD4_S1_ACTUAL_TEMPORAL_SMOOTH_KERNEL_COMPACT_CONTINUITY_R4
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
universe u v

/-- Fixed Mathlib does not have the later parametric-integral
smoothness theorem. Derive it here by differentiating the exact
same compact integral at every order. -/
theorem actualS1_temporal_compact_parameter_kernel_contDiffOn_nat
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (U : Set X) (V K : Set Y) (Uo : IsOpen U) (Vo : IsOpen V) (Kc : IsCompact K)
    (KV : K⊆V) (μ : Measure Y) (μK : μ K<⊤) (n : ℕ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : X→Y→E) (S : ContDiffOn ℝ (n:WithTop ENat) (Function.uncurry F) (U×ˢV)) :
    ContDiffOn ℝ (n:WithTop ENat) (fun z=>∫ y in K,F z y ∂μ) U := by
  induction n generalizing E with
  | zero =>
    exact contDiffOn_zero.mpr (actualS1_temporal_compact_kernel_same_integral_continuous
      U K Uo Kc μ μK F (S.continuousOn.mono (fun _ h=>⟨h.1,KV h.2⟩)))
  | succ n ih =>
    let L : X→L[ℝ]X×Y := (ContinuousLinearMap.id ℝ X).prod (0:X→L[ℝ]Y)
    let F' : X→Y→X→L[ℝ]E := fun x y=>(fderiv ℝ (Function.uncurry F) (x,y)).comp L
    let K' : ((X×Y)→L[ℝ]E)→L[ℝ](X→L[ℝ]E) := L.precomp E
    let A : X→E := fun z=>∫ y in K,F z y ∂μ
    let DA : X→X→L[ℝ]E := fun z=>∫ y in K,F' z y ∂μ
    have JS : ContDiffOn ℝ ((n:WithTop ENat)+1) (Function.uncurry F) (U×ˢV) := by
      simpa only [Nat.cast_succ] using S
    have J := (contDiffOn_succ_iff_fderiv_of_isOpen (Uo.prod Vo)).mp JS
    have FS : ContDiffOn ℝ (n:WithTop ENat) (Function.uncurry F') (U×ˢV) :=
      K'.contDiff.comp_contDiffOn J.2.2
    have DS (x : X) (xU : x∈U) (y : Y) (yK : y∈K) :
        HasFDerivAt (fun z=>F z y) (F' x y) x := by
      have D0 : HasFDerivAt (fun z : X=>(z,y)) L x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const (c:=y) x)
      have D1 := (J.1 (x,y) ⟨xU,KV yK⟩).differentiableAt
        ((Uo.prod Vo).mem_nhds ⟨xU,KV yK⟩)
      exact D1.hasFDerivAt.comp x D0
    have EqD (x : X) (xU : x∈U) : HasFDerivAt A (DA x) x :=
      actualS1_temporal_compact_kernel_same_frechet_derivative U K Uo Kc μ μK F F'
        (JS.continuousOn.mono (fun _ h=>⟨h.1,KV h.2⟩))
        (FS.continuousOn.mono (fun _ h=>⟨h.1,KV h.2⟩)) DS x xU
    have DAreg : ContDiffOn ℝ (n:WithTop ENat) DA U := ih F' FS
    have As : ContDiffOn ℝ ((n:WithTop ENat)+1) A U := by
      apply (contDiffOn_succ_iff_fderiv_of_isOpen Uo).mpr
      refine ⟨fun x X=>(EqD x X).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact DAreg.congr (fun x X=>(EqD x X).fderiv)
    simpa only [Nat.cast_succ,A] using As

theorem actualS1_temporal_compact_parameter_kernel_contDiffOn_infty
    {X E : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (U : Set X) (V K : Set Y) (Uo : IsOpen U) (Vo : IsOpen V) (Kc : IsCompact K)
    (KV : K⊆V) (μ : Measure Y) (μK : μ K<⊤)
    (F : X→Y→E) (S : ContDiffOn ℝ ∞ (Function.uncurry F) (U×ˢV)) :
    ContDiffOn ℝ ∞ (fun z=>∫ y in K,F z y ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact actualS1_temporal_compact_parameter_kernel_contDiffOn_nat U V K Uo Vo Kc KV μ μK n F
    (S.of_le (by simp))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_compact_parameter_kernel_contDiffOn_nat
#print axioms EMClassification.Tod4.actualS1_temporal_compact_parameter_kernel_contDiffOn_infty
