import integration_tod3.SpinActualMarkedSectionDerivative
import integration_tod3.SpinActualMarkedDiracContraction

/-! C30R §8.1: the genuine untwisted Dirac operator on one
physical marked spin bundle. Any native chart computes the same
fibre element. No connection or Dirac gluing is an extra premise. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def chartDirac (F : ActualC30RMarkedSpinLift A) (p : M)
    (u : SpaceModel→Spin) (y : SpaceModel) : Spin :=
  ∑ i,clV (actualMarkedFrameRow (F.coframe p y) i) (F.frameSpinCov p i u y)

def C1Section (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) : Prop :=
  ∀ p y,y∈(A.chart p).target→∀ a,DifferentiableAt ℝ (fun w=>F.writtenSection s p w a) y

theorem actual_marked_dirac_two_chart_reads_agree
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) (d : F.C1Section s) :
    nativeSpinQAction (F.lift p q x) (F.chartDirac p (F.writtenSection s p) (A.chart p x))=
      F.chartDirac q (F.writtenSection s q) (A.chart q x) := by
  let z := A.chart p x
  let y := A.chart q x
  let f := A.transition p q
  let J := actualNativeSpatialJacobian f z
  let P := F.coframe p z
  let Q := F.coframe q y
  let L := F.lift p q x
  have E : f z=y := A.transition_reads hp
  have Lr : F.writtenLift p q z=L := by
    change F.lift p q ((A.chart p).symm (A.chart p x))=F.lift p q x
    rw [(A.chart p).left_inv hp]
  have frame : Q*J=nativeSpinQMatrix L*P := F.physical p q x hp hq
  have dp := d p z ((A.chart p).map_source hp)
  have dq := d q y ((A.chart q).map_source hq)
  have gd (i : Ix3) :
      (∑ a,J a i • F.frameSpinCov q a (F.writtenSection s q) y)=
        nativeSpinQAction L (F.frameSpinCov p i (F.writtenSection s p) z) := by
    have H := F.actual_same_section_covariant_gradient_reads_overlap s hp hq smooth dp dq i
    change (∑ a,J a i • F.frameSpinCov q a (F.writtenSection s q) (f z))=
      nativeSpinQAction (F.writtenLift p q z) (F.frameSpinCov p i (F.writtenSection s p) z) at H
    rwa [E,Lr] at H
  exact actual_native_marked_dirac_clifford_contraction P Q J L
    (F.coframe_rank_in_own_target p ((A.chart p).map_source hp))
    (F.coframe_rank_in_own_target q ((A.chart q).map_source hq))
    (F.unit p q x hp hq) frame _ _ gd

def physicalDirac (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) (x : M) :
    F.PhysicalFiber x :=
  F.write ⟨x,A.memSource x⟩ (F.chartDirac x (F.writtenSection s x) (A.chart x x))

theorem physicalDirac_reads_in_actual_chart_at_point
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    {p x : M} (hp : x∈(A.chart p).source)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) (d : F.C1Section s) :
    F.read ⟨p,hp⟩ (F.physicalDirac s x)=F.chartDirac p (F.writtenSection s p) (A.chart p x) := by
  change nativeSpinQAction (F.lift x p x) (F.chartDirac x (F.writtenSection s x) (A.chart x x))=_
  exact F.actual_marked_dirac_two_chart_reads_agree s (A.memSource x) hp smooth d

theorem physicalDirac_writtenSection_is_actual_written_operator
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) (d : F.C1Section s) (p : M) :
    EqOn (F.writtenSection (F.physicalDirac s) p) (F.chartDirac p (F.writtenSection s p)) (A.chart p).target := by
  intro y hy
  unfold writtenSection
  rw [dite_eq_left hy,F.physicalDirac_reads_in_actual_chart_at_point s _ smooth d,(A.chart p).right_inv hy]
  rfl

theorem physicalDirac_agrees_as_same_fibre_in_every_chart
    (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x)
    {p x : M} (hp : x∈(A.chart p).source)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) (d : F.C1Section s) :
    F.physicalDirac s x=F.write ⟨p,hp⟩ (F.chartDirac p (F.writtenSection s p) (A.chart p x)) := by
  let c : WrittenChart A x := ⟨p,hp⟩
  apply (F.chartEquiv c).injective
  change F.read c (F.physicalDirac s x)=F.read c (F.write c _)
  rw [F.read_write_in_own_chart]
  exact F.physicalDirac_reads_in_actual_chart_at_point s hp smooth d

#print axioms actual_marked_dirac_two_chart_reads_agree
#print axioms physicalDirac_writtenSection_is_actual_written_operator
#print axioms physicalDirac_agrees_as_same_fibre_in_every_chart
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford