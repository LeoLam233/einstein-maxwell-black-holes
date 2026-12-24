import integration_tod3.SpinActualSpatialVolumeAtlas
import integration_tod3.SpinActualPhysicalOrientationFrame
import integration_tod3.SpinActualQuaternionRelativeSign

/-! The actual C30R spin fiber over genuine native charts, with the
chosen physical coframe rather than the coordinate orientation.
Thus an arbitrarily oriented native chart retains its same metric and
strong Dirac tests; the frame is marked rather than replacing the chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function Tod4
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M : Type*} [TopologicalSpace M]

structure ActualC30RMarkedSpinLift (A : ActualSpatialMetricAtlas M) where
  coframe : M→SpaceModel→SpinRealMatrix
  coframeMetric : ∀ p y,y∈(A.chart p).target→(coframe p y).transpose*coframe p y=A.metric p y
  coframeSmooth : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>coframe p y i j) (A.chart p).target
  lift : M→M→M→NativeSpinQuaternion
  unit : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→nativeSpinQNorm (lift p q x)=1
  identity : ∀ p x,x∈(A.chart p).source→lift p p x=actualSpinQOne
  reverse : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
    lift q p x=nativeSpinQConj (lift p q x)
  cocycle : ∀ p q r x,x∈(A.chart p).source→x∈(A.chart q).source→x∈(A.chart r).source→
    nativeSpinQProduct (lift q r x) (lift p q x)=lift p r x
  physical : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
    coframe q (A.chart q x)*
      actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=
      nativeSpinQMatrix (lift p q x)*coframe p (A.chart p x)
  smoothScalar : ∀ p q,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).1)
    ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)
  smoothVector : ∀ p q i,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).2 i)
    ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)

namespace ActualC30RMarkedSpinLift

variable {A : ActualSpatialMetricAtlas M}

def WrittenChart (A : ActualSpatialMetricAtlas M) (x : M) := {p : M // x∈(A.chart p).source}

def physicalSpinorRepresentativeSetoid (F : ActualC30RMarkedSpinLift A) (x : M) :
    Setoid (WrittenChart A x × Spin) where
  r a b := nativeSpinQAction (F.lift a.1.val b.1.val x) a.2=b.2
  iseqv := {
    refl := by
      intro a
      rw [F.identity _ _ a.1.property]
      simp [actualSpinQOne,nativeSpinQAction,clV]
    symm := by
      intro a b h
      have J := (actual_c30r_spin_quaternion_inverse_action
        (F.lift a.1.val b.1.val x) (F.unit _ _ _ a.1.property b.1.property) a.2).2
      change nativeSpinQAction (F.lift b.1.val a.1.val x) b.2=a.2
      rw [F.reverse _ _ _ a.1.property b.1.property,←h]
      exact J
    trans := by
      intro a b c ab bc
      rw [←F.cocycle _ _ _ _ a.1.property b.1.property c.1.property,
        ←actual_c30r_spin_quaternion_compose,ab,bc] }

def PhysicalFiber (F : ActualC30RMarkedSpinLift A) (x : M) :=
  Quotient (F.physicalSpinorRepresentativeSetoid x)

def write (F : ActualC30RMarkedSpinLift A) {x : M}
    (p : WrittenChart A x) (u : Spin) : F.PhysicalFiber x :=
  Quotient.mk _ (p,u)

def read (F : ActualC30RMarkedSpinLift A) {x : M} (p : WrittenChart A x) :
    F.PhysicalFiber x→Spin :=
  Quotient.lift (fun a=>nativeSpinQAction (F.lift a.1.val p.val x) a.2) (by
    intro a b h
    change nativeSpinQAction (F.lift a.1.val b.1.val x) a.2=b.2 at h
    rw [←h,actual_c30r_spin_quaternion_compose,F.cocycle _ _ _ _ a.1.property b.1.property p.property])

theorem read_write_in_own_chart (F : ActualC30RMarkedSpinLift A) {x : M}
    (p : WrittenChart A x) (u : Spin) :
    F.read p (F.write p u)=u := by
  change nativeSpinQAction (F.lift p.val p.val x) u=u
  rw [F.identity _ _ p.property]
  simp [actualSpinQOne,nativeSpinQAction,clV]

theorem write_read_in_own_chart (F : ActualC30RMarkedSpinLift A) {x : M}
    (p : WrittenChart A x) (u : F.PhysicalFiber x) :
    F.write p (F.read p u)=u := by
  refine Quotient.inductionOn u ?_
  intro a
  apply Quotient.sound
  change nativeSpinQAction (F.lift p.val a.1.val x)
    (nativeSpinQAction (F.lift a.1.val p.val x) a.2)=a.2
  rw [actual_c30r_spin_quaternion_compose,F.cocycle _ _ _ _ a.1.property p.property a.1.property,
    F.identity _ _ a.1.property]
  simp [actualSpinQOne,nativeSpinQAction,clV]

def chartEquiv (F : ActualC30RMarkedSpinLift A) {x : M} (p : WrittenChart A x) :
    F.PhysicalFiber x≃Spin :=
  ⟨F.read p,F.write p,F.write_read_in_own_chart p,F.read_write_in_own_chart p⟩

theorem read_actual_overlap (F : ActualC30RMarkedSpinLift A) {x : M} (p q : WrittenChart A x)
    (u : F.PhysicalFiber x) :
    F.read q u=nativeSpinQAction (F.lift p.val q.val x) (F.read p u) := by
  conv_lhs => rw [←F.write_read_in_own_chart p u]
  rfl

def squaredNorm (F : ActualC30RMarkedSpinLift A) {x : M} (u : F.PhysicalFiber x) : ℝ :=
  Quotient.lift (fun a=>sqSpin a.2) (by
    intro a b h
    change nativeSpinQAction (F.lift a.1.val b.1.val x) a.2=b.2 at h
    rw [←h,actual_c30r_spin_quaternion_norm,F.unit _ _ _ a.1.property b.1.property,one_mul]) u

theorem squaredNorm_same_true_frame (F : ActualC30RMarkedSpinLift A) {x : M}
    (p : WrittenChart A x) (u : F.PhysicalFiber x) :
    F.squaredNorm u=sqSpin (F.read p u) := by
  refine Quotient.inductionOn u ?_
  intro a
  change sqSpin a.2=sqSpin (nativeSpinQAction (F.lift a.1.val p.val x) a.2)
  rw [actual_c30r_spin_quaternion_norm,F.unit _ _ _ a.1.property p.property,one_mul]

theorem actual_clifford_coordinates_covary (F : ActualC30RMarkedSpinLift A)
    {x : M} (p q : WrittenChart A x) (v : Tangent) (u : F.PhysicalFiber x) :
    F.write q (clV (nativeSpinQRotate (F.lift p.val q.val x) v) (F.read q u))=
      F.write p (clV v (F.read p u)) := by
  apply (F.chartEquiv q).injective
  change F.read q (F.write q _) = F.read q (F.write p _)
  rw [F.read_write_in_own_chart]
  let L := F.lift p.val q.val x
  have J := (actual_c30r_spin_quaternion_inverse_action L
    (F.unit _ _ _ p.property q.property) (F.read p u)).2
  have K := actual_c30r_spin_quaternion_rotation_intertwines L v (F.read q u)
  change nativeSpinQAction L (clV v (nativeSpinQAction (nativeSpinQConj L) (F.read q u)))=
    clV (nativeSpinQRotate L v) (F.read q u) at K
  have P := F.read_actual_overlap p q u
  change F.read q u=nativeSpinQAction L (F.read p u) at P
  rw [P,J] at K
  rw [P]
  exact K.symm

#print axioms physicalSpinorRepresentativeSetoid
#print axioms chartEquiv
#print axioms squaredNorm_same_true_frame
#print axioms actual_clifford_coordinates_covary
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
