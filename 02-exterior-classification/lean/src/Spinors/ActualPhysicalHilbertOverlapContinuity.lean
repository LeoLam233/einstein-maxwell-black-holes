import integration_tod3.SpinActualMarkedSectionDerivative
import integration_tod3.SpinActualPhysicalHilbertUnitaryOverlap
import integration_tod3.SpinActualCommonCoreLimit

/-! Read the actual physical Spin transition continuously on its
own overlap and use it for genuine finite-chart strong gluing. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

theorem actual_native_spin_quaternion_action_joint_continuous :
    Continuous (fun z : NativeSpinQuaternion×Spin=>nativeSpinQAction z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [nativeSpinQAction,clV,cl,Pi.smul_apply,smul_eq_mul] <;> fun_prop

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualC30RMarkedSpinLift.actual_physical_lift_continuous_on_own_overlap
    (F : ActualC30RMarkedSpinLift A) (p q : M) :
    ContinuousOn (F.lift p q) ((A.chart p).source∩(A.chart q).source) := by
  let W := (A.chart p).source∩(A.chart q).source
  let e := A.chart p
  have E : MapsTo e W (A.spinOverlap p q) := by
    intro x hx
    refine ⟨e.map_source hx.1,?_⟩
    change e.symm (e x)∈(A.chart q).source
    rw [e.left_inv hx.1]
    exact hx.2
  have C := (e.continuousOn.mono (inter_subset_left : W⊆e.source))
  have P₁ : ContinuousOn (fun x=>(F.lift p q x).1) W := by
    refine ((F.smoothScalar p q).continuousOn.comp C E).congr (fun x hx=>?_ )
    exact congrArg (fun y=>(F.lift p q y).1) (e.left_inv hx.1).symm
  have P₂ (i : Ix3) : ContinuousOn (fun x=>(F.lift p q x).2 i) W := by
    refine ((F.smoothVector p q i).continuousOn.comp C E).congr (fun x hx=>?_ )
    exact congrArg (fun y=>(F.lift p q y).2 i) (e.left_inv hx.1).symm
  exact P₁.prodMk (continuousOn_pi.mpr P₂)

theorem ActualC30RMarkedSpinLift.actual_physical_frame_transition_continuously_applies_to_read
    (F : ActualC30RMarkedSpinLift A) (p q : M) (u : M→Spin)
    (U : Set M) (sub : U⊆(A.chart p).source∩(A.chart q).source)
    (uc : ContinuousOn u U) :
    ContinuousOn (fun x=>F.actualSpinHilbertChartChange p q x (actualSpinHilbertOf (u x))) U := by
  have C := ((F.actual_physical_lift_continuous_on_own_overlap p q).mono sub).prodMk uc
  have G := actual_spin_hilbert_read_continuous.comp_continuousOn
    (actual_native_spin_quaternion_action_joint_continuous.comp_continuousOn C)
  refine G.congr (fun x hx=>?_ )
  classical
  rw [ActualC30RMarkedSpinLift.actualSpinHilbertChartChange,dite_eq_left (sub hx),
    actualSpinHilbertQIsometry_at_true_spinor]
  rfl

theorem ActualC30RMarkedSpinLift.actual_marked_chart_hilbert_read_for_one_physical_section
    (F : ActualC30RMarkedSpinLift A) (p q x : M)
    (px : x∈(A.chart p).source) (qx : x∈(A.chart q).source)
    (u : ∀ y,F.PhysicalFiber y) :
    actualSpinHilbertOf (F.writtenSection u q (A.chart q x))=
      F.actualSpinHilbertChartChange p q x (actualSpinHilbertOf (F.writtenSection u p (A.chart p x))) := by
  rw [F.writtenSection_at_actual_point u qx,F.writtenSection_at_actual_point u px]
  exact F.actualSpinHilbertChartChange_reads_same_fibre ⟨p,px⟩ ⟨q,qx⟩ (u x)
#print axioms actual_native_spin_quaternion_action_joint_continuous
#print axioms ActualC30RMarkedSpinLift.actual_physical_frame_transition_continuously_applies_to_read
#print axioms ActualC30RMarkedSpinLift.actual_marked_chart_hilbert_read_for_one_physical_section
end
end EMClassification.Tod3.SpinClifford
