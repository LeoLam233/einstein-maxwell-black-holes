import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_TUBE_LOCAL_INVERSE
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Use only local inverses, as in C30R: no global injectivity of
the tube is asserted, even when the generator returns arbitrarily
close in the original manifold. -/
theorem horizon_generator_actual_tube_local_inverse_from_written
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (F : E → M) (x : E) (p : M)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ SpaceTimeModel)
    (hsrc : ∀ᶠ y in 𝓝 x, F y ∈ (extChartAt STModel p).source)
    (hD : ContDiffAt ℝ (1+1) (extChartAt STModel p ∘ F) x)
    (hInj : Injective (fderiv ℝ (extChartAt STModel p ∘ F) x)) :
    ∃ e : OpenPartialHomeomorph E M, x ∈ e.source ∧ EqOn e F e.source := by
  let J := fderiv ℝ (extChartAt STModel p ∘ F) x
  have hJ : Injective J := hInj
  have hS : Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) hdim).mp hJ
  let L : E ≃L[ℝ] SpaceTimeModel :=
    (LinearEquiv.ofBijective J.toLinearMap ⟨hJ,hS⟩).toContinuousLinearEquiv
  have hδ : HasFDerivAt (extChartAt STModel p ∘ F) L.toContinuousLinearMap x :=
    (hD.differentiableAt (by decide)).hasFDerivAt
  let a := hD.toOpenPartialHomeomorph (extChartAt STModel p ∘ F) hδ (by decide)
  obtain ⟨U,hU,hUo,hxU⟩ := mem_nhds_iff.mp hsrc
  let e := (a.restrOpen U hUo).trans (chartAt SpaceTimeModel p).symm
  have hX : x ∈ a.source := hD.mem_toOpenPartialHomeomorph_source hδ (by decide)
  refine ⟨e,?_,?_⟩
  · change x ∈ (a.restrOpen U hUo).source ∧
      (a.restrOpen U hUo) x ∈ (chartAt SpaceTimeModel p).target
    refine ⟨⟨hX,hxU⟩,?_⟩
    rw [OpenPartialHomeomorph.coe_restrOpen]
    change (chartAt SpaceTimeModel p) (F x) ∈ (chartAt SpaceTimeModel p).target
    apply (chartAt SpaceTimeModel p).map_source
    simpa only [extChartAt_source] using (show F x ∈ (extChartAt STModel p).source from hU hxU)
  · intro y hy
    have hyU : y ∈ U := hy.1.2
    change (extChartAt STModel p).symm (extChartAt STModel p (F y)) = F y
    exact (extChartAt STModel p).left_inv (hU hyU)

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_tube_local_inverse_from_written