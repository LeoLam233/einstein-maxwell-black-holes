import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD4_S1_ACTUAL_TEMPORAL_AUXILIARY_EXP_TRUE_JOINT_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Solve the horizontal transport in the full operator space at
once. The original initial tangent vector is not reselected for
different parameter values, so this one operator moves the whole
radial density. -/
theorem actualS1_linear_transport_has_one_actual_operator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ→E→L[ℝ]E) (AC : ContinuousOn A (Icc (0:ℝ) 1)) :
    ∃ P : ℝ→E→L[ℝ]E, P 0=ContinuousLinearMap.id ℝ E ∧
      (∀ t∈Icc (0:ℝ) 1,HasDerivAt P ((A t).comp (P t)) t) ∧
      ∀ t∈Icc (0:ℝ) 1,∀ v,HasDerivAt (fun s=>P s v) (A t (P t v)) t := by
  let K := ContinuousLinearMap.compL ℝ E E E
  let c := fun t=>K (A t)
  have cC : ContinuousOn c (Icc (0:ℝ) 1) := K.continuous.comp_continuousOn AC
  obtain ⟨P,Z,D⟩ := actual_linear_transport_exists cC (ContinuousLinearMap.id ℝ E)
  refine ⟨P,Z,D,?_⟩
  intro t T v
  let e := ContinuousLinearMap.apply ℝ E v
  have E' : HasFDerivAt e e (P t) := e.hasFDerivAt
  exact E'.comp_hasDerivAt t (D t T)

theorem actualS1_auxiliary_parallel_operator_preserves_bilinear_form
    (g : Cov2) (O : Set SpaceTimeModel)
    (hg : RegularWrittenMetric g O) (gs : ∀ y i j,g y i j=g y j i)
    (gsC : ContinuousOn (chartGamma g) O)
    (x v : ℝ→SpaceTimeModel)
    (X : ∀ t∈Icc (0:ℝ) 1,x t∈O)
    (xD : ∀ t∈Icc (0:ℝ) 1,HasDerivAt x (v t) t)
    (vC : ContinuousOn v (Icc (0:ℝ) 1)) :
    ∃ P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel, P 0=ContinuousLinearMap.id ℝ SpaceTimeModel ∧
      (∀ t∈Icc (0:ℝ) 1,HasDerivAt P ((-chartGamma g (x t) (v t)).comp (P t)) t) ∧
      ∀ t∈Icc (0:ℝ) 1,∀ u w,chartB g (x t) (P t u) (P t w)=chartB g (x 0) u w := by
  let A := fun t=>-chartGamma g (x t) (v t)
  have xc : ContinuousOn x (Icc (0:ℝ) 1) := fun t T=>(xD t T).continuousAt.continuousWithinAt
  have AC : ContinuousOn A (Icc (0:ℝ) 1) := ((gsC.comp xc X).clm_apply vC).neg
  obtain ⟨P,P0,PD,Ppoint⟩ := actualS1_linear_transport_has_one_actual_operator A AC
  refine ⟨P,P0,PD,?_⟩
  intro t T u w
  let f : ℝ→ℝ := fun t=>chartB g (x t) (P t u) (P t w)
  have Der (s : ℝ) (S : s∈Icc (0:ℝ) 1) : HasDerivAt f 0 s := by
    obtain ⟨J,N,B⟩ := hg _ (X s S)
    have Q := chartB_along g _ _ _ J (xD s S) (Ppoint s S u) (Ppoint s S w)
    change HasDerivAt f (chartDB g (x s) (v s) (P s u) (P s w) +
      chartB g (x s) (A s (P s u)) (P s w) +
      chartB g (x s) (P s u) (A s (P s w))) s at Q
    convert Q using 1
    simp only [chartGamma_compatible N gs B,A,neg_apply,map_neg]
    ring
  have F0 : f 0=chartB g (x 0) u w := by simp [f,P0]
  change f t=_
  rw [←F0]
  rcases T.1.eq_or_lt with t0|t0
  · rw [←t0]
  · have R : Icc (0:ℝ) t⊆Icc 0 1 := fun _ Z=>⟨Z.1,Z.2.trans T.2⟩
    obtain ⟨s,S,Z⟩ := exists_deriv_eq_slope f t0
      (fun s Y=>(Der s (R Y)).continuousAt.continuousWithinAt)
      (fun s Y=>(Der s (R (Ioo_subset_Icc_self Y))).differentiableAt.differentiableWithinAt)
    rw [(Der s (R (Ioo_subset_Icc_self S))).deriv,sub_zero] at Z
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp Z.symm).resolve_right t0.ne')

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_linear_transport_has_one_actual_operator
#print axioms EMClassification.Tod4.actualS1_auxiliary_parallel_operator_preserves_bilinear_form