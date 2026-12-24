import TOD4_GRAPH_APPENDIX_ACTUAL_CHORD_AVERAGE_R4

/-! Exact coercivity of the principal averaged columns on the
original full jet chord, using the probability mass of that same
interval. Uniformity does not use the size of the quotient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_average_principal_coercivity
    (F : Ix3→ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ)
    (x e : SpaceModel) (h ell0 : ℝ)
    (cont : ∀ i,ContinuousOn (fun t=>fderiv ℝ (F i) (actualGraphOriginalChord u e h x t))
      (Icc (0:ℝ) 1))
    (ell : ∀ t∈Icc (0:ℝ) 1,∀ a : SpaceModel, ell0*‖a‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,fderiv ℝ (F i) (actualGraphOriginalChord u e h x t)
        (0,0,endUnitAxis j)*a j)*a i) (a : SpaceModel) :
    ell0*‖a‖^2≤∑ i : Ix3,(∑ j : Ix3,
      actualGraphChordAverage (F i) u e h (0,0,endUnitAxis j) x*a j)*a i := by
  let μ := graphUnitIntervalMeasure
  let _ : IsProbabilityMeasure μ := graphUnitIntervalMeasure_probability
  let A := fun i j t=>fderiv ℝ (F i) (actualGraphOriginalChord u e h x t) (0,0,endUnitAxis j)
  have I (i j : Ix3) : Integrable (A i j) μ := by
    have H := (ContinuousLinearMap.apply ℝ ℝ ((0,0,endUnitAxis j):ActualGraphFullJet)).continuous
      |>.comp_continuousOn (cont i)
    exact (H.intervalIntegrable_of_Icc zero_le_one).1
  let H := fun i t=>∑ j : Ix3,A i j t*a j
  have iH (i : Ix3) : Integrable (H i) μ :=
    integrable_finsetSum _ (fun j _=>(I i j).mul_const (a j))
  have Iq : Integrable (fun t=>∑ i : Ix3,H i t*a i) μ :=
    integrable_finsetSum _ (fun i _=>(iH i).mul_const (a i))
  have hN : ∀ᵐ t ∂μ,ell0*‖a‖^2≤∑ i : Ix3,H i t*a i :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht=>ell t (Ioc_subset_Icc_self ht) a)
  have M := integral_mono_ae (integrable_const _) Iq hN
  have hConst : (∫ _t,ell0*‖a‖^2 ∂μ)=ell0*‖a‖^2 := by simp
  rw [hConst,integral_finsetSum _ (fun i _=>(iH i).mul_const (a i))] at M
  have price (i : Ix3) :
      (∫ t,H i t*a i ∂μ)=
        (∑ j : Ix3,actualGraphChordAverage (F i) u e h (0,0,endUnitAxis j) x*a j)*a i := by
    rw [integral_mul_const]
    unfold H
    rw [integral_finsetSum _ (fun j _=>(I i j).mul_const (a j))]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_mul_const]
    have E : actualGraphChordAverage (F i) u e h (0,0,endUnitAxis j) x=(∫ t,A i j t ∂μ) := by
      unfold actualGraphChordAverage
      exact intervalIntegral.integral_of_le zero_le_one
    rw [E]
  simp_rw [price] at M
  exact M

theorem actualGraph_chord_zeroth_load_price
    {W c f : ℝ} (L C F : ℝ) (hW : |W|≤L) (hc : |c|≤C) (hf : |f|≤F) :
    |f+W*c|≤F+L*C := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add hf (mul_le_mul hW hc (abs_nonneg _) ((abs_nonneg W).trans hW))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_average_principal_coercivity
#print axioms EMClassification.Tod4.actualGraph_chord_zeroth_load_price
