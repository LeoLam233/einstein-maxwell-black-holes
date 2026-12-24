import C30RSeatSpin.OriginalPhysicalOriginalFiniteCutAndItsRealSphereFramesAutomaticallyProduceTheWholeMarkedSpinLift
import Mathlib.Topology.LocallyConstant.Basic

/-! The original physical orientation mark is not independently
chosen for the two-sided Dirac copy. It is constant on each actual
connected chart target, and is literally its original value at the
marked centre of that same physical chart. No overlap, however,
is required to be connected. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Topology Tod4 SpinClifford PairedGeometry RestHarmonic
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {N : Type*} [TopologicalSpace N] {A : ActualSpatialMetricAtlas N}

theorem the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target
    (o : RestActualSpatialClosedOrientedTwo A)
    (connected : ∀ p,SimplyConnectedSpace (A.chart p).source) :
    ∀ p y,y∈(A.chart p).target→ o.sign p y=o.sign p (A.chart p p) := by
  intro p y hy
  let e := A.chart p
  let E : e.source ≃ₜ e.target := e.toHomeomorphSourceTarget
  haveI : SimplyConnectedSpace e.source := connected p
  haveI : PreconnectedSpace e.target := by
    refine ⟨?_⟩
    have h : Set.range E=(Set.univ : Set e.target) := Set.range_eq_univ.mpr E.surjective
    rw [←h]
    exact isPreconnected_range E.continuous
  let f : e.target→ℝ := fun x=>o.sign p x.val
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 (by
    intro x
    exact (continuous_subtype_val.continuousAt (x:=x)).eventually (o.signLocal p x.val x.property))
  let F : LocallyConstant e.target ℝ := ⟨f,hf⟩
  let c : e.target := ⟨e p,e.map_source (A.memSource p)⟩
  exact F.apply_eq_of_preconnectedSpace ⟨y,hy⟩ c

theorem the_same_native_spin_lift_is_written_on_every_whole_physical_chart_with_its_already_selected_actual_centre_orientation
    (o : RestActualSpatialClosedOrientedTwo A) (W : ActualC30RMarkedSpinLift A)
    (connected : ∀ p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1)
    (physical : ∀p y,W.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) :
    let σ : N→ℝ := fun p=>o.sign p (A.chart p p)
    (∀p,σ p=1 ∨ σ p= -1) ∧
    ∀p y,y∈(A.chart p).target→W.coframe p y=actualPhysicalOrientedSpinCoframe (σ p) (A.metric p y) := by
  intro σ
  refine ⟨?_,?_⟩
  · intro p
    have one : σ p*σ p=1 := unit p _ ((A.chart p).map_source (A.memSource p))
    have factor : (σ p-1)*(σ p+1)=0 := by nlinarith only [one]
    rcases mul_eq_zero.mp factor with eq|eq
    · exact Or.inl (sub_eq_zero.mp eq)
    · exact Or.inr (by linarith only [eq])
  · intro p y hy
    have read : o.sign p y=σ p :=
      the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target o connected p y hy
    rw [physical p y,read]

#print axioms the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target
#print axioms the_same_native_spin_lift_is_written_on_every_whole_physical_chart_with_its_already_selected_actual_centre_orientation
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
