import TOD4_S1_ACTUAL_TEMPORAL_TRUE_LINEAR_PARALLEL_ARC
import TOD4_S1_ACTUAL_TEMPORAL_TRUE_PARALLEL_RADIAL_MEASURE_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Positive definiteness at the genuine initial tangent space
makes a bilinear-preserving parallel operator a true bijective
linear isometry onto the moved tangent space. -/
theorem actualS1_auxiliary_original_parallel_operator_is_bijective
    (G : Cov2) (x z : SpaceTimeModel) (P : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (pos : ∀ v≠(0:SpaceTimeModel),0<chartB G x v v)
    (pair : ∀ v w,chartB G z (P v) (P w)=chartB G x v w) :
    Bijective P := by
  have PI : Injective P := by
    intro a b E
    by_contra N
    have Q : P (a-b)=0 := by rw [map_sub,E,sub_self]
    have H := pos (a-b) (sub_ne_zero.mpr N)
    rw [←pair (a-b) (a-b),Q,map_zero] at H
    exact (lt_irrefl 0 H)
  exact ⟨PI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=P.toLinearMap) rfl).mp PI⟩

theorem actualS1_auxiliary_parallel_transports_radial_averages_on_original_arc
    (g : Cov2) (O : Set SpaceTimeModel) (hg : RegularWrittenMetric g O)
    (gs : ∀ y i j,g y i j=g y j i) (gsC : ContinuousOn (chartGamma g) O)
    (x v : ℝ→SpaceTimeModel) (X : ∀ t∈Icc (0:ℝ) 1,x t∈O)
    (xD : ∀ t∈Icc (0:ℝ) 1,HasDerivAt x (v t) t)
    (vC : ContinuousOn v (Icc (0:ℝ) 1))
    (positive : ∀ u≠(0:SpaceTimeModel),0<chartB g (x 0) u u) :
    ∃ P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel, P 0=ContinuousLinearMap.id ℝ SpaceTimeModel ∧
      (∀ t∈Icc (0:ℝ) 1,HasDerivAt P ((-chartGamma g (x t) (v t)).comp (P t)) t) ∧
      ∀ t∈Icc (0:ℝ) 1,∀ ψ : ℝ→ℝ,∀ h : SpaceTimeModel→ℝ,
        (∫ a,actualS1MetricRadialDensity g ψ (x t,a)*h a)=
          ∫ a,actualS1MetricRadialDensity g ψ (x 0,a)*h (P t a) := by
  obtain ⟨P,P0,PD,PE⟩ := actualS1_auxiliary_parallel_operator_preserves_bilinear_form g O
    hg gs gsC x v X xD vC
  refine ⟨P,P0,PD,?_⟩
  intro t T ψ h
  let Q := (LinearEquiv.ofBijective (P t).toLinearMap
     (actualS1_auxiliary_original_parallel_operator_is_bijective g (x 0) (x t) (P t)
       positive (PE t T))).toContinuousLinearEquiv
  exact actualS1_metric_radial_integral_preserved_by_original_parallel g (x 0) (x t)
    Q (PE t T) ψ h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_original_parallel_operator_is_bijective
#print axioms EMClassification.Tod4.actualS1_auxiliary_parallel_transports_radial_averages_on_original_arc