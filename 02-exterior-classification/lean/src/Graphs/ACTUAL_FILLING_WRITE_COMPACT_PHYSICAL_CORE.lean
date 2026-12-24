import TOD4_GRAPH_ACTUAL_FILLING_SMOOTH_CORE_LINEAR_JET_R10

/-! The actual compactly supported manifold scalar has a smooth
written representative with true zero extension across the
coordinate edge. This is the original localized height used by the
physical finite-rank approximation and compact divergence tests. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

def actualFillingWriteCompactChart
    (e : OpenPartialHomeomorph B SpaceModel) (u : B→ℝ) : SpaceModel→ℝ := by
  classical
  exact e.target.piecewise (u ∘ e.symm) (fun _=>0)

theorem actualFilling_written_compact_chart_same_smooth
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (uK : HasCompactSupport u)
    (uS : tsupport u⊆e.source) :
    let v := actualFillingWriteCompactChart e u
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v⊆e '' tsupport u ∧
      ∀ x∈e.target,v=ᶠ[𝓝 x] (u ∘ e.symm) := by
  intro v
  classical
  let K := e '' tsupport u
  have KC : IsCompact K := uK.image_of_continuousOn (e.continuousOn.mono uS)
  have KT : K⊆e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (uS hx)
  have same (y : SpaceModel) (hy : y∈e.target) : v y=u (e.symm y) :=
    piecewise_eq_of_mem _ _ _ hy
  have off (y : SpaceModel) (hy : y∉K) : v y=0 := by
    by_cases ht : y∈e.target
    · have z : e.symm y∉tsupport u := fun h=>hy ⟨e.symm y,h,e.right_inv ht⟩
      rw [same y ht,image_eq_zero_of_notMem_tsupport z]
    · exact piecewise_eq_of_notMem _ _ _ ht
  have S : tsupport v⊆K := by
    apply closure_minimal _ KC.isClosed
    intro y h
    by_contra h'
    exact h (off y h')
  have g (x : SpaceModel) (hx : x∈e.target) : v=ᶠ[𝓝 x] (u ∘ e.symm) :=
    (e.open_target.eventually_mem hx).mono same
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,KC.of_isClosed_subset (isClosed_tsupport _) S,S,g⟩
  intro y
  by_cases ht : y∈e.target
  · exact ((actualFilling_written_scalar_smooth_on_same_chart e he u U).contDiffAt
      (e.open_target.mem_nhds ht)).congr_of_eventuallyEq (g y ht)
  · have q : y∉K := fun h=>ht (KT h)
    exact contDiffAt_const.congr_of_eventuallyEq
      ((KC.isClosed.isOpen_compl.eventually_mem q).mono off)

theorem actualFilling_written_compact_chart_same_derivative
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (uK : HasCompactSupport u)
    (uS : tsupport u⊆e.source) (y : SpaceModel) (hy : y∈e.target) (v : SpaceModel) :
    chartDirectional v (actualFillingWriteCompactChart e u) y =
      chartDirectional v (u ∘ e.symm) y := by
  have eR := (actualFilling_written_compact_chart_same_smooth e he u U uK uS).2.2.2 y hy
  exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L v) eR.fderiv_eq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_written_compact_chart_same_smooth
#print axioms EMClassification.Tod4.actualFilling_written_compact_chart_same_derivative