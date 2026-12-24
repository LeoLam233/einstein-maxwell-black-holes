import TOD4_S1_ACTUAL_WIDENED_ARCLENGTH_SAME_PHYSICAL_UNIT_TIMELIKE_PIECE
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TOD6_HORIZON_ACTUAL_AUX_NULL_METRIC_PHYSICAL_RECHART

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A finite set of actual piece-end times is the only possible loss
of differentiability in a chosen physical piecewise smooth word. -/
theorem actualS1_ae_interior_property_from_whole_finite_leg_interiors
    (a : ℕ→ℝ) (n : ℕ) (P : ℝ→Prop)
    (legs : ∀ j<n,∀ t∈Ioo (a j) (a (j+1)),P t) :
    ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo (a 0) (a n)→P t := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ T=>False.elim (not_lt_of_ge T.1.le T.2)
  | succ n ih =>
    have A := ih (fun j J=>legs j (J.trans n.lt_succ_self))
    have N : ∀ᵐ t ∂(volume : Measure ℝ),t≠a n := by
      apply ae_iff.mpr
      have E : {t : ℝ | ¬(t≠a n)}={a n} := by ext; simp
      rw [E,measure_singleton]
    filter_upwards [N,A] with t N A T
    rcases lt_or_gt_of_ne N with L|R
    · exact A ⟨T.1,L⟩
    · exact legs n n.lt_succ_self t ⟨R,T.2⟩

end
end EMClassification.Tod4

namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The glued whole original finite word, with the marked positive
unit speed of each separate smooth leg, now has its own a.e. unit
tangent and original widened cone in any receiving native chart.
No jets are required to agree at the finite joins. -/
theorem ClassificationInput.actualS1_actual_compact_widened_unit_word_has_native_ae_jet
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ)
    (γ : ℝ→M) (a : ℕ→ℝ) (n : ℕ)
    (legs : ∀ j<n,∃ c : ℝ→M,EqOn c γ (Icc (a j) (a (j+1))) ∧
      ∀ t∈Ioo (a j) (a (j+1)),∀ p,c t∈(extChartAt STModel p).source→
        let b := (extChartAt STModel p)∘c
        ∃ u,HasDerivAt b u t ∧ H.originalAuxiliaryNullMetric V p (b t) u u=1 ∧
          let B := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (b t)) (writtenTime V p (b t)) ε
          B u u<0 ∧ B u (writtenTime V p (b t))<0) :
    ∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo (a 0) (a n)→
      ∀ p,γ t∈(extChartAt STModel p).source→
        let b := (extChartAt STModel p)∘γ
        let u := deriv b t
        DifferentiableAt ℝ b t ∧ H.originalAuxiliaryNullMetric V p (b t) u u=1 ∧
          let B := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (b t)) (writtenTime V p (b t)) ε
          B u u<0 ∧ B u (writtenTime V p (b t))<0 := by
  apply Tod4.actualS1_ae_interior_property_from_whole_finite_leg_interiors a n
  intro j J t T p P b u
  obtain ⟨c,E,F⟩ := legs j J
  have eq : c t=γ t := E ⟨T.1.le,T.2.le⟩
  obtain ⟨w,D,A,L,W⟩ := F t T p (eq.symm ▸ P)
  let k := (extChartAt STModel p)∘c
  have ev : k =ᶠ[𝓝 t] b := by
    filter_upwards [isOpen_Ioo.mem_nhds T] with s S
    exact congrArg (extChartAt STModel p) (E ⟨S.1.le,S.2.le⟩)
  have db : HasDerivAt b w t := D.congr_of_eventuallyEq ev.symm
  have eb : k t=b t := congrArg (extChartAt STModel p) eq
  change H.originalAuxiliaryNullMetric V p (k t) w w=1 at A
  change Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (k t)) (writtenTime V p (k t)) ε w w<0 at L
  change Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (k t)) (writtenTime V p (k t)) ε
    w (writtenTime V p (k t))<0 at W
  rw [eb] at A L W
  have hw : u=w := db.deriv
  exact ⟨db.differentiableAt,hw.symm ▸ A,hw.symm ▸ L,hw.symm ▸ W⟩

end
end EMClassification
#print axioms EMClassification.Tod4.actualS1_ae_interior_property_from_whole_finite_leg_interiors
#print axioms EMClassification.ClassificationInput.actualS1_actual_compact_widened_unit_word_has_native_ae_jet

