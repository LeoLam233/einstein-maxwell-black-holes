import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_HESSIAN_CLASSICAL_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_TESTED_CHAIN_LIMIT_R2

/-! Read the original graph's C¹,α output as ordinary local C¹
and as the same three true directional slopes and actual tested
first derivatives. No smooth reparametrization is made. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_assembled_local_C1_Holder_reads
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ)
    (α C : ℝ) (hα : 0<α)
    (D : ∀ x∈Ω,HasFDerivAt u (actualGraphDerivativeAssemble V x) x)
    (Q : ∀ x∈Ω,∀ y∈Ω,∀ i : Ix3,|V x i-V y i|≤C*(dist x y)^α) :
    ContDiffOn ℝ 1 u Ω ∧
    (∀ x∈Ω,∀ i : Ix3, fderiv ℝ u x (endUnitAxis i)=V x i) ∧
    (∀ i : Ix3,ContinuousOn (fun x=>fderiv ℝ u x (endUnitAxis i)) Ω) ∧
    ∀ i : Ix3,TestedWeakDerivative volume Ω (endUnitAxis i) u (fun x=>fderiv ℝ u x (endUnitAxis i)) := by
  have Vc (i : Ix3) : ContinuousOn (fun x=>V x i) Ω := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let B : ℝ := abs C+1
    have B₀ : 0<B := by dsimp [B]; positivity
    let δ := (ε/B)^(1/α)
    have δp : 0<δ := Real.rpow_pos_of_pos (div_pos hε B₀) _
    have R (y : SpaceModel) (hy : y∈Ω) (h : dist y x<δ) : dist (V y i) (V x i)<ε := by
      rw [Real.dist_eq]
      have M := (Q y hy x hx i).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg dist_nonneg _))
      have s : (dist y x)^α<δ^α := Real.rpow_lt_rpow dist_nonneg h hα
      have p : δ^α=ε/B := by
        unfold δ
        rw [←Real.rpow_mul (div_nonneg hε.le B₀.le),one_div,inv_mul_cancel₀ hα.ne',Real.rpow_one]
      have L : (|C| * (dist y x)^α)<ε := by
        have E := (lt_div_iff₀ B₀).1 (s.trans_eq p)
        dsimp [B] at E
        nlinarith only [E,Real.rpow_nonneg (dist_nonneg : 0≤dist y x) α]
      exact M.trans_lt L
    exact ⟨δ,δp,R⟩
  have J : ContinuousOn (fun x=>actualGraphDerivativeAssemble V x) Ω := by
    unfold actualGraphDerivativeAssemble
    exact continuousOn_finsetSum _ (fun i _=>(Vc i).smul continuousOn_const)
  have uC : ContDiffOn ℝ 1 u Ω := by
    rw [show (1:WithTop ENat)=(0:WithTop ENat)+1 by simp]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen).mpr
      ⟨fun x hx=>(D x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (contDiffOn_zero.mpr J).congr (fun x hx=>(D x hx).fderiv)
  have E (x : SpaceModel) (hx : x∈Ω) (i : Ix3) : fderiv ℝ u x (endUnitAxis i)=V x i := by
    rw [(D x hx).fderiv,actualGraphDerivativeAssemble_reads,Finset.sum_eq_single i]
    · have eq : endUnitAxis i i=1 := by simp [endUnitAxis]
      rw [eq,one_mul]
    · intro j _ hj
      have eq : endUnitAxis i j=0 := by simp [endUnitAxis,Ne.symm hj]
      rw [eq,zero_mul]
    · simp
  refine ⟨uC,E,fun i=>(Vc i).congr (fun x hx=>E x hx i),?_⟩
  intro i φ hφ
  have T := actualGraph_integrate_smooth_flux_on_test Ω (endUnitAxis i) u φ hφ uC
  change (∫ x,φ x*fderiv ℝ u x (endUnitAxis i))=-(∫ x,chartDirectional (endUnitAxis i) φ x*u x)
  change (∫ x,φ x*fderiv ℝ u x (endUnitAxis i))+(∫ x,chartDirectional (endUnitAxis i) φ x*u x)=0 at T
  linarith only [T]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_assembled_local_C1_Holder_reads
