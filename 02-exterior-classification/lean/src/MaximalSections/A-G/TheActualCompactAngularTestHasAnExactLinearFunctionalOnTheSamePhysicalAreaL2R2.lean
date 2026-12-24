import C30RTod5TheSameMeasuredAngularMetricPaysItsActualWrittenDensityAndFullOpenSupportOnItsOwnCarrierR4
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

variable {C : Type*} [TopologicalSpace C] [T2Space C] [MeasurableSpace C] [BorelSpace C]

/-- Literal physical test density, extended by zero outside its own true chart. -/
def c30rTod5ActualCompactAngularAreaTest (A : ActualOriginalAngleMetricAtlas C)
    (i : C) (p : LabelPlane→ℝ) : C→ℝ :=
  (A.chart i).source.indicator (fun x=>p (A.chart i x)/A.realDensity i (A.chart i x))

/-- The same angular chart scalar divided by its actual area factor is a
bounded linear functional on physical L². Its zero extension is justified
by the old compact support, not by an auxiliary whole-angle function. -/
theorem c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
    (A : ActualOriginalAngleMetricAtlas C) (i : C) (μ : Measure C)
    (positive : ∀ z∈(A.chart i).target,0<A.realDensity i z)
    [IsLocallyFiniteMeasure μ]
    (p : LabelPlane→ℝ) (pc : Continuous p) (pk : HasCompactSupport p)
    (pt : tsupport p⊆(A.chart i).target) :
    let q := c30rTod5ActualCompactAngularAreaTest A i p
    let e := A.chart i
    Continuous q ∧ HasCompactSupport q ∧
    ∃ N : Lp ℝ 2 μ→L[ℝ]ℝ,
      ∀ (u : Lp ℝ 2 μ),N u=∫ x,u x*q x ∂μ := by
  classical
  intro q e
  let V := e.symm '' tsupport p
  have k : IsCompact V := pk.image_of_continuousOn (e.continuousOn_symm.mono pt)
  have vc : IsClosed V := k.isClosed
  have sub : V⊆e.source := by
    rintro _ ⟨a,U,rfl⟩
    exact e.map_target (pt U)
  have z₀ (x : C) (off : x∉V) : q x=0 := by
    by_cases hx:x∈e.source
    · have t : e x∉tsupport p := fun t=>off ⟨e x,t,e.left_inv hx⟩
      change e.source.indicator (fun x=>p (e x)/A.realDensity i (e x)) x=0
      rw [indicator_of_mem hx,image_eq_zero_of_notMem_tsupport t,zero_div]
    · exact indicator_of_notMem hx _
  have qc : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx:x∈e.source
    · have H : ContinuousAt e x := e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
      have D : ContinuousAt (A.realDensity i) (e x) :=
        (A.densityContinuous i).continuousAt (e.open_target.mem_nhds (e.map_source hx))
      have E : ContinuousAt (fun y:C=>p (e y)/A.realDensity i (e y)) x :=
        (pc.continuousAt.comp H).div (D.comp H) (positive (e x) (e.map_source hx)).ne'
      refine E.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.eventually_mem hx] with y Y
      exact indicator_of_mem Y _
    · have h : x∉V := fun t=>hx (sub t)
      have eq : q=ᶠ[𝓝 x] fun _=>0 := (vc.isOpen_compl.eventually_mem h).mono z₀
      exact continuousAt_const.congr_of_eventuallyEq eq
  have QK : HasCompactSupport q := k.of_isClosed_subset (isClosed_tsupport q) (by
    apply closure_minimal _ vc
    intro x h
    by_contra n
    exact h (z₀ x n))
  have Q₂ : MemLp q 2 μ := qc.memLp_of_hasCompactSupport QK
  let Q := Q₂.toLp q
  refine ⟨qc,QK,innerSL ℝ Q,fun u=>?_⟩
  change inner ℝ Q u=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Q₂.coeFn_toLp] with x X
  change inner ℝ (Q x) (u x)=u x*q x
  rw [show Q x=q x from X,Real.inner_apply,mul_comm]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
