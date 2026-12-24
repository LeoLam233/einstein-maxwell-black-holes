import integration_tod3.SpinActualMarkedPhysicalFibre
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Copy an actual physical atlas and its Spin(3) lift together.
The coordinate changes are literally the original changes. Reversing
all three written coframe rows changes the orientation in dimension
three, retains the same metric, and leaves the same quaternion
transition, since global negation commutes with every rotation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

namespace ActualSpatialMetricAtlas

def homeomorphCopiedChart (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p : M) :
    OpenPartialHomeomorph M SpaceModel :=
  e.toOpenPartialHomeomorph.trans (A.chart (e p))

theorem homeomorphCopiedChart_source (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p : M) :
    (A.homeomorphCopiedChart e p).source=e ⁻¹' (A.chart (e p)).source := by
  rw [homeomorphCopiedChart,OpenPartialHomeomorph.trans_source]
  simp

theorem homeomorphCopiedChart_mem_old_source (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N)
    (p x : M) (h : x∈(A.homeomorphCopiedChart e p).source) : e x∈(A.chart (e p)).source := by
  rw [A.homeomorphCopiedChart_source e p] at h
  exact h
theorem homeomorphCopiedChart_target (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p : M) :
    (A.homeomorphCopiedChart e p).target=(A.chart (e p)).target := by
  rw [homeomorphCopiedChart,OpenPartialHomeomorph.trans_target]
  simp

theorem homeomorphCopiedChart_point (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p x : M) :
    A.homeomorphCopiedChart e p x=A.chart (e p) (e x) := rfl

theorem homeomorphCopiedChart_back (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p : M) (y : SpaceModel) :
    e ((A.homeomorphCopiedChart e p).symm y)=(A.chart (e p)).symm y := by
  exact e.apply_symm_apply _

theorem homeomorphCopiedChart_transition (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p q : M) :
    (fun y=>A.homeomorphCopiedChart e q ((A.homeomorphCopiedChart e p).symm y))=A.transition (e p) (e q) := by
  funext y
  change A.homeomorphCopiedChart e q ((A.homeomorphCopiedChart e p).symm y)=
    A.chart (e q) ((A.chart (e p)).symm y)
  rw [homeomorphCopiedChart_point,homeomorphCopiedChart_back]

def homeomorphCopiedAtlas (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) : ActualSpatialMetricAtlas M where
  chart := A.homeomorphCopiedChart e
  memSource := fun p=>(A.homeomorphCopiedChart_source e p).symm ▸ A.memSource (e p)
  metric := A.metric ∘ e
  metricPositive := fun p y hy=>A.metricPositive (e p) y (A.homeomorphCopiedChart_target e p ▸ hy)
  metricSmooth := fun p i j=>(A.homeomorphCopiedChart_target e p).symm ▸ A.metricSmooth (e p) i j
  transitionDiff := by
    intro p q x hx
    have xp := (A.homeomorphCopiedChart_source e p) ▸ hx.1
    have xq := (A.homeomorphCopiedChart_source e q) ▸ hx.2
    rw [A.homeomorphCopiedChart_transition e p q,A.homeomorphCopiedChart_point]
    exact A.transitionDiff (e p) (e q) (e x) ⟨xp,xq⟩
  metricTransition := by
    intro p q x hx
    have xp := (A.homeomorphCopiedChart_source e p) ▸ hx.1
    have xq := (A.homeomorphCopiedChart_source e q) ▸ hx.2
    rw [A.homeomorphCopiedChart_transition e p q,A.homeomorphCopiedChart_point]
    exact A.metricTransition (e p) (e q) (e x) ⟨xp,xq⟩

theorem homeomorphCopiedAtlas_writtenOverlap (A : ActualSpatialMetricAtlas N) (e : M≃ₜ N) (p q : M) :
    ((A.homeomorphCopiedAtlas e).chart p).target ∩
      ((A.homeomorphCopiedAtlas e).chart p).symm ⁻¹' ((A.homeomorphCopiedAtlas e).chart q).source=
      (A.chart (e p)).target ∩ (A.chart (e p)).symm ⁻¹' (A.chart (e q)).source := by
  ext y
  change y∈(A.homeomorphCopiedChart e p).target ∧
    (A.homeomorphCopiedChart e p).symm y∈(A.homeomorphCopiedChart e q).source ↔ _
  rw [A.homeomorphCopiedChart_target e p,A.homeomorphCopiedChart_source e q]
  change _ ∧ e ((A.homeomorphCopiedChart e p).symm y)∈(A.chart (e q)).source↔_
  simp only [A.homeomorphCopiedChart_back,Set.mem_inter_iff,Set.mem_preimage]

end ActualSpatialMetricAtlas

namespace ActualC30RMarkedSpinLift

variable {A : ActualSpatialMetricAtlas N}

def negativeCoframeCopy (F : ActualC30RMarkedSpinLift A) : ActualC30RMarkedSpinLift A where
  coframe := fun p y=> -F.coframe p y
  coframeMetric := by
    intro p y hy
    rw [Matrix.transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    exact F.coframeMetric p y hy
  coframeSmooth := fun p i j=>(F.coframeSmooth p i j).neg
  lift := F.lift
  unit := F.unit
  identity := F.identity
  reverse := F.reverse
  cocycle := F.cocycle
  physical := by
    intro p q x hp hq
    rw [Matrix.neg_mul,Matrix.mul_neg,F.physical p q x hp hq]
  smoothScalar := F.smoothScalar
  smoothVector := F.smoothVector

def homeomorphCopiedSpinLift (F : ActualC30RMarkedSpinLift A) (e : M≃ₜ N) :
    ActualC30RMarkedSpinLift (A.homeomorphCopiedAtlas e) where
  coframe := F.coframe ∘ e
  coframeMetric := fun p y hy=>F.coframeMetric (e p) y (A.homeomorphCopiedChart_target e p ▸ hy)
  coframeSmooth := fun p i j=> (A.homeomorphCopiedChart_target e p).symm ▸ F.coframeSmooth (e p) i j
  lift := fun p q x=>F.lift (e p) (e q) (e x)
  unit := fun p q x hp hq=>F.unit (e p) (e q) (e x)
    (A.homeomorphCopiedChart_mem_old_source e p x hp) (A.homeomorphCopiedChart_mem_old_source e q x hq)
  identity := fun p x hp=>F.identity (e p) (e x) (A.homeomorphCopiedChart_mem_old_source e p x hp)
  reverse := fun p q x hp hq=>F.reverse (e p) (e q) (e x)
    (A.homeomorphCopiedChart_mem_old_source e p x hp) (A.homeomorphCopiedChart_mem_old_source e q x hq)
  cocycle := fun p q r x hp hq hr=>F.cocycle (e p) (e q) (e r) (e x)
    (A.homeomorphCopiedChart_mem_old_source e p x hp) (A.homeomorphCopiedChart_mem_old_source e q x hq) (A.homeomorphCopiedChart_mem_old_source e r x hr)
  physical := by
    intro p q x hp hq
    change F.coframe (e q) (A.homeomorphCopiedChart e q x)*
      actualSpatialTransferMatrix (fderiv ℝ (fun y=>A.homeomorphCopiedChart e q
        ((A.homeomorphCopiedChart e p).symm y)) (A.homeomorphCopiedChart e p x))=_
    rw [A.homeomorphCopiedChart_transition e p q,A.homeomorphCopiedChart_point,A.homeomorphCopiedChart_point]
    exact F.physical (e p) (e q) (e x) (A.homeomorphCopiedChart_mem_old_source e p x hp) (A.homeomorphCopiedChart_mem_old_source e q x hq)
  smoothScalar := by
    intro p q
    rw [A.homeomorphCopiedAtlas_writtenOverlap e p q]
    exact (F.smoothScalar (e p) (e q)).congr (fun y _=>by
      change (F.lift (e p) (e q) (e ((A.homeomorphCopiedChart e p).symm y))).1=_
      rw [A.homeomorphCopiedChart_back])
  smoothVector := by
    intro p q i
    rw [A.homeomorphCopiedAtlas_writtenOverlap e p q]
    exact (F.smoothVector (e p) (e q) i).congr (fun y _=>by
      change (F.lift (e p) (e q) (e ((A.homeomorphCopiedChart e p).symm y))).2 i=_
      rw [A.homeomorphCopiedChart_back])

theorem actual_the_literally_copied_opposite_frame_retains_the_original_metric_and_every_native_quaternion
    (F : ActualC30RMarkedSpinLift A) (e : M≃ₜ N) :
    let G := F.negativeCoframeCopy.homeomorphCopiedSpinLift e
    (∀ p y,G.coframe p y= -F.coframe (e p) y) ∧
    (∀ p y,(G.coframe p y).det= -(F.coframe (e p) y).det) ∧
    (∀ p q x,G.lift p q x=F.lift (e p) (e q) (e x)) := by
  intro G
  refine ⟨fun _ _=>rfl,?_,fun _ _ _=>rfl⟩
  intro p y
  change (-F.coframe (e p) y).det= -(F.coframe (e p) y).det
  rw [Matrix.det_neg]
  norm_num [Ix3]

#print axioms homeomorphCopiedSpinLift
#print axioms actual_the_literally_copied_opposite_frame_retains_the_original_metric_and_every_native_quaternion
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
