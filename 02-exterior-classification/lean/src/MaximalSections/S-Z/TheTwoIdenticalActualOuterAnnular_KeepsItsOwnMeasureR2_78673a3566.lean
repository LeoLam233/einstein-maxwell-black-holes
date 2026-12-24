import TOD4_GRAPH_ACTUAL_OUTER_SMOOTH_TEST_LIMIT_SAME_FLUX_R5

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Split the actual global weak test only after its sharp limit.
The two Cartesian annuli have the same integral because they are
the same geometric annulus on the two reflected pages. The
remainder need only be nonnegative on its physical measure:
it is never imposed a Cartesian chart at its signed join. -/
theorem c30rTod5_the_actual_reflected_outer_annular_flux_of_one_page_is_nonpositive_without_recharting_the_other_physical_points
    {X:Type*}[MeasurableSpace X](μ:Measure X)
    (U V:Set X)(Um:MeasurableSet U)(Vm:MeasurableSet V)(UV:Disjoint U V)
    (u P:X→ℝ)(um:Measurable u)(Pi:Integrable P μ)
    (B:ℝ)(Bp:0<B)
    (tests:∀ n:ℕ,(∫ x,actualOuterSmoothTruncationMultiplier B (1/((n:ℝ)+1)) (u x)*P x ∂μ)=0):
    let F:=fun x=>if B < |u x| then P x else 0
    (∫ x in U,F x ∂μ)=(∫ x in V,F x ∂μ)→
    (∀ x,x∉U∪V→|u x|≤B ∨ 0≤P x)→
    (∫ x in U,F x ∂μ)≤0:=by
  intro F eq off
  let A:=U∪V
  have Am:MeasurableSet A:=Um.union Vm
  let E:={x:X|B < |u x|}
  have Em:MeasurableSet E:=measurableSet_lt measurable_const (continuous_abs.measurable.comp um)
  have Fe:F=E.indicator P:=by
    funext x
    by_cases h:B < |u x| <;> simp [F,E,h]
  have Fi:Integrable F μ:=Fe.symm ▸ Pi.indicator Em
  have h0:(∫ x,F x ∂μ)=0:=actualOuter_same_smooth_test_null_flux_limits_to_original_sharp_test μ u P um Pi B Bp tests
  have pos:0≤∫ x in Aᶜ,F x ∂μ:=by
    apply integral_nonneg_of_ae ((ae_restrict_iff' Am.compl).mpr (Eventually.of_forall ?_))
    intro x xA
    rcases off x xA with low|high
    · simp [F,not_lt.mpr low]
    · by_cases s:B < |u x| <;> simp [F,s,high]
  have split:(∫ x in A,F x ∂μ)+(∫ x in Aᶜ,F x ∂μ)=0:=by
    rw [←setIntegral_union disjoint_compl_right Am.compl Fi.integrableOn Fi.integrableOn,
      union_compl_self,setIntegral_univ]
    exact h0
  have read:(∫ x in A,F x ∂μ)=(∫ x in U,F x ∂μ)+(∫ x in V,F x ∂μ):=
    setIntegral_union UV Vm Fi.integrableOn Fi.integrableOn
  rw [read,←eq] at split
  linarith only [split,pos]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_reflected_outer_annular_flux_of_one_page_is_nonpositive_without_recharting_the_other_physical_points
