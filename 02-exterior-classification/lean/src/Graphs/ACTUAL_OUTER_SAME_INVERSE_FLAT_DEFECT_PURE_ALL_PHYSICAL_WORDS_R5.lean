import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_INVERSE_DENSITY_PURE_ALL_WORDS_R6

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

set_option maxHeartbeats 1100000 in
/-- Keeping the exact physical identity Q−η=Q(η−g)η retains
one full radial power in every genuine inverse-defect word. -/
theorem actualOuter_same_critical_inverse_flat_defect_has_all_native_pure_words
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (i j : Ix4) :
    actualOuterAllCartesianWeightedRates
      (fun x=>((C.metric (restTimeWrittenSlice τ x))⁻¹) i j-originalRestFlatMetric i j) 1 actualOuterPureWeight := by
  let U := restActualExteriorOpen S
  have O : IsOpen U := rest_actual_exterior_isOpen S
  let Q := fun x : SpaceModel=>(C.metric (restTimeWrittenSlice τ x))⁻¹
  let F := originalRestFlatMetric
  let p := fun x : SpaceModel=>F-C.metric (restTimeWrittenSlice τ x)
  have tq (a b : Ix4) : ContDiffOn ℝ ∞ (fun x=>Q x a b) U := by
    change ContDiffOn ℝ ∞ (fun x=>((C.metric (restTimeWrittenSlice τ x))⁻¹) a b) U
    have T : ∀ x∈U, (C.metric (restTimeWrittenSlice τ x)).det≠0 :=
      fun x X=>(C.negativeDet _ (tail x X)).ne
    apply actualMatrix_inverse_coefficient_contDiffOn U (fun x=>C.metric (restTimeWrittenSlice τ x))
    · intro a b
      have G := rest_original_stationary_state_smooth C τ (Sum.inl (a,b)) U (fun x X=>tail x X)
      have P := G.add (contDiffOn_const (c:=F a b))
      apply P.congr
      intro x _
      change _=(C.metric (restTimeWrittenSlice τ x) a b-F a b)+F a b
      ring
    · exact T
  have tp (a b : Ix4) : ContDiffOn ℝ ∞ (fun x=>p x a b) U := by
    have Q := rest_original_stationary_state_smooth C τ (Sum.inl (a,b)) U (fun x X=>tail x X)
    apply Q.neg.congr
    intro x _
    change F a b-C.metric (restTimeWrittenSlice τ x) a b= - (C.metric (restTimeWrittenSlice τ x) a b-F a b)
    ring
  have Y (a b : Ix4) : actualOuterAllCartesianWeightedRates (fun x=>Q x a b) 0 actualOuterPureWeight :=
    (actualOuter_same_critical_chart_inverse_and_density_all_native_pure_rates L tail).1 a b
  have X (a b : Ix4) : actualOuterAllCartesianWeightedRates (fun x=>p x a b) 1 actualOuterPureWeight := by
    let u := C.state τ (Sum.inl (a,b))
    have Y := (actualOuter_same_critical_chart_full_physical_state_and_mixed_rates L tail).1 (Sum.inl (a,b))
    have US : ContDiffOn ℝ ∞ u U := rest_original_stationary_state_smooth C τ (Sum.inl (a,b)) U (fun x X=>tail x X)
    have P := actualOuter_same_pure_word_rates_multiply S (fun _=> -1) u 0 1 contDiffOn_const US
      (actualOuter_same_constant_has_pure_order_zero (-1)) Y
    apply actualOuter_same_weighted_word_rate_congr_on_end S _ _ 1 actualOuterPureWeight ?_ P
    intro x _
    change (-1)*(C.metric (restTimeWrittenSlice τ x) a b-F a b)=F a b-C.metric (restTimeWrittenSlice τ x) a b
    ring
  let v := fun (a : Ix4) (z : SpaceModel)=>∑ b : Ix4,Q z i b*p z b a
  have vS (a : Ix4) : ContDiffOn ℝ ∞ (v a) U :=
    ContDiffOn.sum (fun b _=>(tq i b).mul (tp b a))
  have vR (a : Ix4) : actualOuterAllCartesianWeightedRates (v a) 1 actualOuterPureWeight :=
    actualOuter_same_weighted_word_rate_finite_sum_on_end S Finset.univ
      (fun b z=>Q z i b*p z b a) 1 actualOuterPureWeight (fun b _=>(tq i b).mul (tp b a))
      (fun b _=>actualOuter_same_pure_word_rates_multiply S _ _ 0 1 (tq i b) (tp b a) (Y i b) (X b a))
  let w := fun z : SpaceModel=>∑ a : Ix4,v a z*F a j
  have U1 : actualOuterAllCartesianWeightedRates w 1 actualOuterPureWeight :=
    actualOuter_same_weighted_word_rate_finite_sum_on_end S Finset.univ
      (fun a z=>v a z*F a j) 1 actualOuterPureWeight (fun a _=>(vS a).mul contDiffOn_const)
      (fun a _=>actualOuter_same_pure_word_rates_multiply S _ _ 1 0 (vS a) contDiffOn_const
        (vR a) (actualOuter_same_constant_has_pure_order_zero _))
  apply actualOuter_same_weighted_word_rate_congr_on_end S _ _ 1 actualOuterPureWeight ?_ U1
  intro x X
  have H := rest_actual_inverse_diff_same_flat C.metric (restTimeWrittenSlice τ x)
    (isUnit_iff_ne_zero.mpr (C.negativeDet _ (tail x X)).ne)
  have E := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) H
  change Q x i j-F i j=((Q x*p x)*F) i j at E
  rw [Matrix.mul_apply] at E
  exact E.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_critical_inverse_flat_defect_has_all_native_pure_words

