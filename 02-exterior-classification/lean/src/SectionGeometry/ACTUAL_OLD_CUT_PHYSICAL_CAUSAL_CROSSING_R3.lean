import TOD4_S1_ACTUAL_PHYSICAL_CUT_NATIVE_ROOM_OVERLAP_R4
import TOD4_S1_ACTUAL_CAUSAL_CURVE_STRICT_CONORMAL_CROSSING

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification.Tod4
noncomputable section

/-- The physical sign change at a differentiable stated contact
comes from the actual positive derivative, without asking that
the whole original path be smooth beyond that contact. -/
theorem actualS1_same_positive_derivative_pays_signed_local_crossing
    (f : ℝ→ℝ) (t d : ℝ) (D : HasDerivAt f d t) (P : 0<d) (Z : f t=0) :
    (∀ᶠ s in 𝓝[<] t,f s<0) ∧ (∀ᶠ s in 𝓝[>] t,0<f s) := by
  have B : ∀ᶠ s in 𝓝[≠] t,0<slope f t s :=
    D.tendsto_slope.eventually (Ioi_mem_nhds P)
  refine ⟨?_,?_⟩
  · have I : 𝓝[<] t≤𝓝[≠] t := nhdsWithin_mono _ (fun _ T=>ne_of_lt T)
    filter_upwards [B.filter_mono I,(self_mem_nhdsWithin : Iio t∈𝓝[<] t)] with s S H
    rw [slope_def_field,Z,sub_zero,div_pos_iff] at S
    rcases S with S|S
    · exact ((sub_neg.mpr H).not_gt S.2).elim
    · exact S.1
  · have I : 𝓝[>] t≤𝓝[≠] t := nhdsWithin_mono _ (fun _ T=>ne_of_gt T)
    filter_upwards [B.filter_mono I,(self_mem_nhdsWithin : Ioi t∈𝓝[>] t)] with s S H
    rw [slope_def_field,Z,sub_zero,div_pos_iff] at S
    rcases S with S|S
    · exact S.1
    · have H' : t<s := H
      exact ((not_lt_of_ge (sub_nonneg.mpr H'.le)) S.2).elim

theorem ActualS1PhysicalCutRoom.same_actual_future_chart_arc_crosses_with_both_signs
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    {g : MetricField M} {V : ∀ x : M,TVec x} {S : Set M}
    (I : ActualS1PhysicalCutRoom g V S) (x : M) (X : x∈I.U) (XS : x∈S)
    (γ : ℝ→SpaceTimeModel) (t : ℝ) (v : SpaceTimeModel)
    (Z : γ t=extChartAt STModel I.a x) (J : HasDerivAt γ v t)
    (C : ChartCausal (coordTensor g I.a) (writtenTime V I.a) (γ t) v) :
    let d := (Prod.fst : ℝ×SpaceModel→ℝ)∘I.e.symm
    (∀ᶠ s in 𝓝[<] t,d (γ s)<0) ∧ (∀ᶠ s in 𝓝[>] t,0<d (γ s)) := by
  intro d
  obtain ⟨D,P,_,_⟩ := I.jet x X XS
  rw [Z] at C
  have R : ContDiffAt ℝ ∞ d (γ t) := by rw [Z]; exact D
  have J' := (R.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t J
  have H : 0<fderiv ℝ d (γ t) v := by rw [Z]; exact P v C
  have E : d (γ t)=0 := by rw [Z]; exact (I.eq0 x X).mp XS
  exact actualS1_same_positive_derivative_pays_signed_local_crossing (d∘γ) t _ J' H E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_positive_derivative_pays_signed_local_crossing
#print axioms EMClassification.Tod4.ActualS1PhysicalCutRoom.same_actual_future_chart_arc_crosses_with_both_signs