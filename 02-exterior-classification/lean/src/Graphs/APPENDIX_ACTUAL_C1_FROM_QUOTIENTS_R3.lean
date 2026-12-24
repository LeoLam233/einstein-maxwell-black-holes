import TOD4_GRAPH_APPENDIX_ACTUAL_SCALED_WEAK_GAP_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_DERIVATIVE_R2
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The uniform Hölder estimates of the original punctured quotient
family give the same graph's C¹,α representative without
redefining its values. Actual space volume supplies a dense set
of original differentiability points by Rademacher. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_Rademacher_dense_in_original_open
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (x : SpaceModel) (hx : x∈Ω)
    (ε : ℝ) (hε : 0<ε) :
    ∃ y∈Ω,dist x y<ε ∧ DifferentiableAt ℝ u y := by
  let V := Ω∩ball x ε
  have Vo : IsOpen V := hΩ.inter isOpen_ball
  have xV : x∈V := ⟨hx,mem_ball_self hε⟩
  have hp : 0<(volume : Measure SpaceModel) V := Vo.measure_pos volume ⟨x,xV⟩
  have hA := hu.ae_differentiableAt (μ:=(volume : Measure SpaceModel))
  by_contra! M
  have hsub : V⊆{y : SpaceModel | ¬ DifferentiableAt ℝ u y} := by
    rintro y ⟨hy,hb⟩
    exact M y hy (by simpa only [mem_ball,dist_comm y x] using hb)
  exact hp.ne' (le_antisymm ((measure_mono hsub).trans_eq (ae_iff.mp hA)) bot_le)

theorem actualGraph_Holder_quotients_give_same_C1
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (α C : ℝ) (hα : 0<α) (hC : 0≤C)
    (hQ : ∀ i : Ix3,∀ᶠ t in 𝓝[≠] (0:ℝ),∀ x∈Ω,∀ y∈Ω,
      |actualGraphDifferenceQuotient u (endUnitAxis i) t x-
        actualGraphDifferenceQuotient u (endUnitAxis i) t y|≤C*(dist x y)^α) :
    ∃ V : SpaceModel→Ix3→ℝ,
      (∀ x∈Ω,HasFDerivAt u (actualGraphDerivativeAssemble V x) x) ∧
      ∀ x∈Ω,∀ y∈Ω,∀ i : Ix3,|V x i-V y i|≤C*(dist x y)^α := by
  classical
  let M := fun r : ℝ=>C*r^α
  have m₀ : Tendsto M (𝓝 0) (𝓝 0) := by
    have H : ContinuousAt (fun r : ℝ=>r^α) 0 :=
      continuousAt_id.rpow_const (Or.inr hα.le)
    have A := H.tendsto.const_mul C
    simpa only [M,Real.zero_rpow hα.ne',mul_zero] using A
  have small (x : SpaceModel) (hx : x∈Ω) (ε : ℝ) (hε : 0<ε) :
      ∃ y∈Ω,M (dist x y)<ε ∧ DifferentiableAt ℝ u y := by
    obtain ⟨δ,hδ,hcut⟩ := Metric.mem_nhds_iff.1 (m₀ (Iio_mem_nhds hε))
    obtain ⟨y,hy,hxy,hD⟩ := actualGraph_Rademacher_dense_in_original_open u L hu Ω hΩ x hx δ hδ
    have q : dist x y∈ball (0:ℝ) δ := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
      exact hxy
    exact ⟨y,hy,hcut q,hD⟩
  have prod (i : Ix3) :
      ∃ V : SpaceModel→ℝ,(∀ x∈Ω,HasDerivAt (fun t : ℝ=>u (x+t • endUnitAxis i)) (V x) 0) ∧
        ∀ x∈Ω,∀ y∈Ω,|V x-V y|≤M (dist x y) := by
    have E : ∀ᶠ t in 𝓝[≠] (0:ℝ),∀ x∈Ω,∀ y∈Ω,
        dist (actualGraphDifferenceQuotient u (endUnitAxis i) t x)
          (actualGraphDifferenceQuotient u (endUnitAxis i) t y)≤M (dist x y) := by
      simpa only [M,Real.dist_eq] using hQ i
    obtain ⟨v,vlim,vhold⟩ := actualGraph_dense_uniform_modulus_produces_limits
      (𝓝[≠] (0:ℝ)) (actualGraphDifferenceQuotient u (endUnitAxis i)) Ω M E
      (fun x hx ε hε=>by
        obtain ⟨y,hy,A,hy'⟩ := small x hx ε hε
        exact ⟨y,hy,A,_,actualGraph_directional_limit_exists_at_differentiable u y (endUnitAxis i) hy'⟩)
    exact ⟨v,fun x hx=>actualGraph_directional_limit_reads_same_graph u x (endUnitAxis i) (v x)
      (vlim x hx),by simpa only [Real.dist_eq] using vhold⟩
  choose v vd vh using prod
  let V := fun x i=>v i x
  have hold (x : SpaceModel) (hx : x∈Ω) (y : SpaceModel) (hy : y∈Ω) (i : Ix3) :
      |V x i-V y i|≤C*(dist x y)^α := vh i x hx y hy
  refine ⟨V,?_,hold⟩
  intro x hx
  obtain ⟨R,hR,inc⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hx)
  exact actualGraph_full_derivative_from_same_partial_holder u V x R C α hR hC hα
    (fun y hy i=>vd i y (inc hy))
    (fun y hy i=>by simpa only [dist_eq_norm] using hold y (inc hy) x hx i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Rademacher_dense_in_original_open
#print axioms EMClassification.Tod4.actualGraph_Holder_quotients_give_same_C1
