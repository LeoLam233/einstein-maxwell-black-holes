import integration_tod3.SpinActualMarkedFramedCoboundary
import integration_tod3.SpinActualDiscreteOverlapTrivialization
import integration_tod3.SpinActualRelativeCycleFromTrueCover

/-! On a genuine simply connected collar, two marked spin lifts
of the same physical frames differ by local constant central signs.
Their difference is computed from the actual Spin→SO(3) matrix
and trivialized by the true covering lift, rather than asserted as
an abstract uniqueness of spin structures. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinObstruction
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def ActualC30RMarkedSpinLift.asPhysicalPrelift (F : ActualC30RMarkedSpinLift A) :
    ActualC30RMarkedSpinPrelift A where
  coframe := F.coframe
  coframeMetric := F.coframeMetric
  coframeSmooth := F.coframeSmooth
  lift := F.lift
  unit := F.unit
  physical := F.physical
  smoothScalar := F.smoothScalar
  smoothVector := F.smoothVector

def actualMarkedLiftComparisonSign (F G : ActualC30RMarkedSpinLift A) (p q x : M) : ZMod 2 :=
  actual_marked_relative_overlap_sign F.asPhysicalPrelift G p q x

theorem actual_marked_lift_comparison_sign_reads
    (F G : ActualC30RMarkedSpinLift A) (same : F.coframe=G.coframe)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    actualSpinLiftSign (actualMarkedLiftComparisonSign F G p q x) (G.lift p q x)=F.lift p q x :=
  actual_marked_relative_sign_reads_product F.asPhysicalPrelift G same hp hq

theorem actual_marked_lift_comparison_on_physical_overlap_is_locally_constant
    (F G : ActualC30RMarkedSpinLift A) (same : F.coframe=G.coframe)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    actualMarkedLiftComparisonSign F G p q=ᶠ[𝓝 x]
      (fun _=>actualMarkedLiftComparisonSign F G p q x) := by
  let e := A.chart p
  have y : e x∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨e.map_source hp,?_⟩
    change e.symm (e x)∈(A.chart q).source
    rwa [e.left_inv hp]
  have C : ContinuousAt e x := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
  have E := (actual_marked_relative_sign_locally_constant_in_real_overlap
    F.asPhysicalPrelift G same y).comp_tendsto C
  filter_upwards [E,e.open_source.eventually_mem hp] with z h hz
  change actualMarkedLiftComparisonSign F G p q (e.symm (e z))=
    actualMarkedLiftComparisonSign F G p q (e.symm (e x)) at h
  simpa only [e.left_inv hz,e.left_inv hp] using h

theorem actual_marked_lift_comparison_sign_cocycle
    (F G : ActualC30RMarkedSpinLift A) (same : F.coframe=G.coframe)
    {p q r x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (hr : x∈(A.chart r).source) :
    actualMarkedLiftComparisonSign F G p q x+actualMarkedLiftComparisonSign F G q r x=
      actualMarkedLiftComparisonSign F G p r x := by
  have a := actual_marked_lift_comparison_sign_reads F G same hp hq
  have b := actual_marked_lift_comparison_sign_reads F G same hq hr
  have c := actual_marked_lift_comparison_sign_reads F G same hp hr
  rw [←F.cocycle p q r x hp hq hr,←b,←a,actual_spin_lift_sign_product,G.cocycle p q r x hp hq hr] at c
  rw [add_comm]
  exact (actual_spin_lift_sign_injective (G.lift p r x) (G.unit p r x hp hr) c).symm

theorem actual_marked_lifts_are_same_on_simply_connected_physical_collar
    [LocallyPathConnectedSpace M] [SimplyConnectedSpace M]
    (F G : ActualC30RMarkedSpinLift A) (same : F.coframe=G.coframe) (base : M) :
    ∃ q : M→M→ZMod 2,
      (∀ p x,x∈(A.chart p).source→q p=ᶠ[𝓝 x](fun _=>q p x)) ∧
      ∀ p r x,x∈(A.chart p).source→x∈(A.chart r).source→
        actualSpinLiftSign (q p x+q r x) (G.lift p r x)=F.lift p r x := by
  let E : ActualDiscreteOverlapCharge M (ZMod 2) :=
    { U := fun p=>(A.chart p).source
      open_U := fun p=>(A.chart p).open_source
      mem_U := A.memSource
      edge := actualMarkedLiftComparisonSign F G
      reflexive := by
        intro p x hp
        have H := actual_marked_lift_comparison_sign_reads F G same hp hp
        rw [F.identity p x hp] at H
        have J : actualSpinLiftSign (0:ZMod 2) (G.lift p p x)=actualSpinQOne := by
          rw [G.identity p x hp]
          exact ite_eq_left rfl
        exact actual_spin_lift_sign_injective _ (G.unit p p x hp hp) (H.trans J.symm)
      continuousGerm := fun p r x h=>actual_marked_lift_comparison_on_physical_overlap_is_locally_constant
        F G same h.1 h.2
      cocycle := fun _ _ _ _ h=>actual_marked_lift_comparison_sign_cocycle F G same h.1.1 h.1.2 h.2 }
  obtain ⟨q,Q,C⟩ := E.actual_global_trivialization base
  refine ⟨q,Q,?_⟩
  intro p r x hp hr
  have J := C p r x ⟨hp,hr⟩
  change q r x=q p x+actualMarkedLiftComparisonSign F G p r x at J
  have L : q p x+q r x=actualMarkedLiftComparisonSign F G p r x := by
    rw [J,←add_assoc,ActualDualWalk.zmod_two_add_self,zero_add]
  rw [L]
  exact actual_marked_lift_comparison_sign_reads F G same hp hr

#print axioms actual_marked_lift_comparison_sign_reads
#print axioms actual_marked_lift_comparison_on_physical_overlap_is_locally_constant
#print axioms actual_marked_lift_comparison_sign_cocycle
#print axioms actual_marked_lifts_are_same_on_simply_connected_physical_collar
end
end EMClassification.Tod3.SpinClifford