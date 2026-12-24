import integration_tod3.SpinActualPeriodicHilbertEstimates

/-! Row-by-row expression for the true Galerkin residual, with
quantitative L² matrix multipliers. No pointwise bound on trial
functions or on their gradients is required. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

def physicalPeriodGradCoord (i : Fin 3) : CubeGrad→L[ℝ] ℝ :=
  innerSL ℝ (periodGradBasis i)

theorem physicalPeriodGradCoord_apply (i : Fin 3) (v : CubeGrad) :
    physicalPeriodGradCoord i v=v i := inner_periodGradBasis i v

theorem physicalPeriodGradCoord_norm_le (i : Fin 3) : ‖physicalPeriodGradCoord i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have H : ‖periodGradBasis i‖=1 := by simp [periodGradBasis]
  change ‖inner ℝ (periodGradBasis i) v‖≤1*‖v‖
  rw [Real.norm_eq_abs,←H]
  exact abs_real_inner_le_norm _ _

def physicalPeriodLpCoord (T : ℝ) (i : Fin 3) : PeriodCellGradient T→L[ℝ] PeriodCellScalar T :=
  (physicalPeriodGradCoord i).compLpL 2 (actualCubePeriodMeasure T)

theorem physicalPeriodLpCoord_norm_apply (T : ℝ) (i : Fin 3) (v : PeriodCellGradient T) :
    ‖physicalPeriodLpCoord T i v‖≤‖v‖ := by
  have H := (physicalPeriodGradCoord i).norm_compLpL_le (p:=2) (μ:=actualCubePeriodMeasure T)
  exact ((physicalPeriodLpCoord T i).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (H.trans (physicalPeriodGradCoord_norm_le i)) (norm_nonneg _)).trans_eq
      (one_mul _))

theorem physicalPeriodLpCoord_ae (T : ℝ) (i : Fin 3) (v : PeriodCellGradient T) :
    physicalPeriodLpCoord T i v =ᵐ[actualCubePeriodMeasure T] fun x=>v x i :=
  ((physicalPeriodGradCoord i).coeFn_compLpL v).mono
    (fun _ h=>h.trans (physicalPeriodGradCoord_apply i _))

theorem periodGradMatrix_coordinate (A : Fin 3→Fin 3→CubePoint→ℝ)
    (x : CubePoint) (v : CubeGrad) (i : Fin 3) :
    periodGradMatrix A x v i=∑ j,A i j x*v j := by
  rw [←inner_periodGradBasis i (periodGradMatrix A x v),real_inner_comm,periodGradMatrix_pair]
  have E (k : Fin 3) : (∑ j,A k j x*periodGradBasis i k*v j) =
      if k=i then ∑ j,A i j x*v j else 0 := by
    by_cases h : k=i
    · subst k
      simp [periodGradBasis]
    · have J : periodGradBasis i k=0 := by simp [periodGradBasis,h]
      simp [h,J]
  simp_rw [E]
  simp

theorem chartDivergenceScalar_actual_rows (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (x : CubePoint) :
    chartDivergenceScalar A p x=
      ∑ i,(periodGradMatrix (fun k j=>realAxisD i (A k j)) x (writtenCubeGradient p x) i+
        periodGradMatrix A x (writtenCubeGradient (realAxisD i p) x) i) := by
  unfold chartDivergenceScalar
  apply Finset.sum_congr rfl
  intro i _
  simp only [periodGradMatrix_coordinate,writtenCubeGradient_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [writtenCubeDirectional_mul _ _ (hA i j) (smooth_chartDirectional hp _) i x]
  have H := realAxisD_mixed p hp i j x
  change realAxisD i (A i j) x*realAxisD j p x+A i j x*realAxisD i (realAxisD j p) x=_
  rw [H]

theorem actual_Galerkin_residual_L2
    (T : ℝ) (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (C : ℝ) (C₀ : 0≤C) (hC : ∀ᵐ x ∂actualCubePeriodMeasure T,‖periodGradMatrix A x‖≤C)
    (C' : Fin 3→ℝ) (C'₀ : ∀ i,0≤C' i)
    (hC' : ∀ i,∀ᵐ x ∂actualCubePeriodMeasure T,‖periodGradMatrix (fun k j=>realAxisD i (A k j)) x‖≤C' i)
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) :
    ∃ R : PeriodCellScalar T,R =ᵐ[actualCubePeriodMeasure T] chartDivergenceScalar A p ∧
      ‖R‖≤∑ i,(C' i*‖actualPeriodGradient T p hp‖+
        C*‖actualPeriodGradient T (realAxisD i p) (smooth_chartDirectional hp _)‖) := by
  let μ := actualCubePeriodMeasure T
  let d := actualPeriodGradient T p hp
  let dd := fun i=>actualPeriodGradient T (realAxisD i p) (smooth_chartDirectional hp _)
  let B := periodGradMatrix A
  let B' := fun i=>periodGradMatrix (fun k j=>realAxisD i (A k j))
  have aB : AEStronglyMeasurable B μ :=
    (periodGradMatrix_continuous A (fun i j=>(hA i j).continuous)).aestronglyMeasurable
  have aB' (i : Fin 3) : AEStronglyMeasurable (B' i) μ :=
    (periodGradMatrix_continuous _ (fun k j=>(smooth_chartDirectional (hA k j) _).continuous)).aestronglyMeasurable
  let K := stationaryGraphL2Coefficient μ B aB C C₀ hC
  let K' := fun i=>stationaryGraphL2Coefficient μ (B' i) (aB' i) (C' i) (C'₀ i) (hC' i)
  let V := fun i=>physicalPeriodLpCoord T i (K' i d)+physicalPeriodLpCoord T i (K (dd i))
  refine ⟨∑ i,V i,?_ ,?_⟩
  · have pr (i : Fin 3) :
        (V i) =ᵐ[μ] fun x=>B' i x (writtenCubeGradient p x) i+
          B x (writtenCubeGradient (realAxisD i p) x) i := by
      filter_upwards [physicalPeriodLpCoord_ae T i (K' i d),physicalPeriodLpCoord_ae T i (K (dd i)),
        stationaryGraphL2Coefficient_ae_read μ (B' i) (aB' i) (C' i) (C'₀ i) (hC' i) d,
        stationaryGraphL2Coefficient_ae_read μ B aB C C₀ hC (dd i),
        MemLp.coeFn_toLp (actualCell_continuous_memLp T _ (writtenCubeGradient_continuous p hp)),
        MemLp.coeFn_toLp (actualCell_continuous_memLp T _ (writtenCubeGradient_continuous
          (realAxisD i p) (smooth_chartDirectional hp _))),
        Lp.coeFn_add (physicalPeriodLpCoord T i (K' i d)) (physicalPeriodLpCoord T i (K (dd i)))] with
        x a b c e hd hdd hadd
      rw [hadd]
      change (physicalPeriodLpCoord T i (K' i d)) x+(physicalPeriodLpCoord T i (K (dd i))) x=_
      rw [a,b]
      change (K' i d x) i+(K (dd i) x) i=_
      rw [c,e,show d x=writtenCubeGradient p x from hd,
        show dd i x=writtenCubeGradient (realAxisD i p) x from hdd]
    have Vsum (I : Finset (Fin 3)) : (∑ i∈I,V i) =ᵐ[μ] fun x=>
        ∑ i∈I,(B' i x (writtenCubeGradient p x) i+B x (writtenCubeGradient (realAxisD i p) x) i) := by
      classical
      induction I using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change ((0 : PeriodCellScalar T) : CubePoint→ℝ) =ᵐ[μ] (0 : CubePoint→ℝ)
        exact Lp.coeFn_zero ℝ 2 μ
      | @insert i I hi IH =>
        simp only [Finset.sum_insert hi]
        exact (Lp.coeFn_add (V i) (∑ j∈I,V j)).trans
          ((pr i).mp (IH.mono (fun x e j=>congrArg₂ (·+·) j e)))
    exact (Vsum Finset.univ).trans (ae_of_all μ (fun x=>(chartDivergenceScalar_actual_rows A hA p hp x).symm))
  · have h₁ (i : Fin 3) : ‖physicalPeriodLpCoord T i (K' i d)‖≤C' i*‖d‖ :=
      (physicalPeriodLpCoord_norm_apply T i _).trans (actual_periodMatrixCLM_apply_bound T _ _ _ _ _ _)
    have h₂ (i : Fin 3) : ‖physicalPeriodLpCoord T i (K (dd i))‖≤C*‖dd i‖ :=
      (physicalPeriodLpCoord_norm_apply T i _).trans (actual_periodMatrixCLM_apply_bound T _ _ _ _ _ _)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>
      (norm_add_le _ _).trans (add_le_add (h₁ i) (h₂ i))))

#print axioms chartDivergenceScalar_actual_rows
#print axioms actual_Galerkin_residual_L2
end
end EMClassification.Tod3.SpinWeak
