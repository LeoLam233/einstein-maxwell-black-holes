import integration_tod3.SpinActualMarkedPhysicalFibre
import integration_tod3.SpinActualPhysicalPreliftCorrection

/-! A physically marked local lift, with the orientation correction in
the orthonormal coframe and not in the underlying metric chart. A mod-two
coboundary for the true triple defects yields the full physical Spin
atlas. Identity and inverse are consequences of the corrected triple
law, not extra compatibility requirements on the initial branches. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_native_spin_quaternion_unit_identity (q : NativeSpinQuaternion) :
    nativeSpinQProduct actualSpinQOne q=q ∧ nativeSpinQProduct q actualSpinQOne=q := by
  constructor <;> apply Prod.ext
  · simp only [nativeSpinQProduct,actualSpinQOne]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,actualSpinQOne,cross3] <;> spin_components
  · simp only [nativeSpinQProduct,actualSpinQOne]
    spin_components
  · funext i
    fin_cases i <;> simp only [nativeSpinQProduct,actualSpinQOne,cross3] <;> spin_components

theorem actual_native_spin_quaternion_action_unit_inverse (q : NativeSpinQuaternion)
    (h : nativeSpinQNorm q=1) :
    nativeSpinQProduct q (nativeSpinQConj q)=actualSpinQOne ∧
      nativeSpinQProduct (nativeSpinQConj q) q=actualSpinQOne := by
  constructor
  · simpa only [h,actualSpinQOne] using actual_native_quaternion_prod_conj q
  · have J : nativeSpinQConj (nativeSpinQConj q)=q := by
      apply Prod.ext
      · rfl
      · simp [nativeSpinQConj]
    have K := actual_native_quaternion_prod_conj (nativeSpinQConj q)
    rw [J,actual_native_quaternion_conj_norm,h] at K
    exact K

theorem actual_native_spin_unit_idempotent (q : NativeSpinQuaternion)
    (h : nativeSpinQNorm q=1) (idempotent : nativeSpinQProduct q q=q) :
    q=actualSpinQOne := by
  have H := (actual_native_spin_quaternion_action_unit_inverse q h).2
  have X := congrArg (nativeSpinQProduct (nativeSpinQConj q)) idempotent
  rw [←actual_spin_quaternion_product_assoc,H,(actual_native_spin_quaternion_unit_identity q).1] at X
  exact X

theorem actual_native_spin_unit_inverse_unique (q u : NativeSpinQuaternion)
    (h : nativeSpinQNorm q=1) (inv : nativeSpinQProduct u q=actualSpinQOne) :
    u=nativeSpinQConj q := by
  have H := (actual_native_spin_quaternion_action_unit_inverse q h).1
  calc
    _=nativeSpinQProduct u actualSpinQOne := (actual_native_spin_quaternion_unit_identity u).2.symm
    _=nativeSpinQProduct u (nativeSpinQProduct q (nativeSpinQConj q)) := congrArg (nativeSpinQProduct u) H.symm
    _=nativeSpinQProduct (nativeSpinQProduct u q) (nativeSpinQConj q) :=
      (actual_spin_quaternion_product_assoc u q _).symm
    _=_ := by rw [inv,(actual_native_spin_quaternion_unit_identity (nativeSpinQConj q)).1]

variable {M : Type*} [TopologicalSpace M]

structure ActualC30RMarkedSpinPrelift (A : ActualSpatialMetricAtlas M) where
  coframe : M→SpaceModel→SpinRealMatrix
  coframeMetric : ∀ p y,y∈(A.chart p).target→(coframe p y).transpose*coframe p y=A.metric p y
  coframeSmooth : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>coframe p y i j) (A.chart p).target
  lift : M→M→M→NativeSpinQuaternion
  unit : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→nativeSpinQNorm (lift p q x)=1
  physical : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
    coframe q (A.chart q x)*actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=
      nativeSpinQMatrix (lift p q x)*coframe p (A.chart p x)
  smoothScalar : ∀ p q,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).1)
    ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)
  smoothVector : ∀ p q i,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).2 i)
    ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)

namespace ActualC30RMarkedSpinPrelift
variable {A : ActualSpatialMetricAtlas M}

def defect (F : ActualC30RMarkedSpinPrelift A) (p q r x : M) : ZMod 2 :=
  actualNativeRelativeSpinSign (nativeSpinQProduct (F.lift q r x) (F.lift p q x)) (F.lift p r x)

theorem actual_coframe_rank (F : ActualC30RMarkedSpinPrelift A) (p : M) (y : SpaceModel)
    (hy : y∈(A.chart p).target) : IsUnit (F.coframe p y).det := by
  apply isUnit_iff_ne_zero.mpr
  intro e
  have D := congrArg Matrix.det (F.coframeMetric p y hy)
  rw [Matrix.det_mul,Matrix.det_transpose,e,zero_mul] at D
  exact (A.metricPositive p y hy).ne' D.symm

theorem defect_reads_physical_product (F : ActualC30RMarkedSpinPrelift A) {p q r x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source) :
    actualSpinLiftSign (F.defect p q r x) (F.lift p r x)=nativeSpinQProduct (F.lift q r x) (F.lift p q x) :=
  (A.physical_spin_lift_defect_is_only_relative_sign hp hq hr _ _ _
    (F.actual_coframe_rank p _ ((A.chart p).map_source hp)) _ _ _
    (F.unit _ _ _ hp hq) (F.unit _ _ _ hq hr) (F.unit _ _ _ hp hr)
    (F.physical _ _ _ hp hq) (F.physical _ _ _ hq hr) (F.physical _ _ _ hp hr)).2.2

theorem defect_true_marked_cocycle (F : ActualC30RMarkedSpinPrelift A) {p q r s x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (hr : x∈(A.chart r).source) (hs : x∈(A.chart s).source) :
    F.defect p q r x+F.defect p r s x=F.defect q r s x+F.defect p q s x :=
  actual_native_three_lift_defect_cocycle _ _ _ _ _ _ (F.unit _ _ _ hp hs) _ _ _ _
    (F.defect_reads_physical_product hp hq hr).symm (F.defect_reads_physical_product hp hr hs).symm
    (F.defect_reads_physical_product hq hr hs).symm (F.defect_reads_physical_product hp hq hs).symm

def corrected_physical_marked_lift
    (F : ActualC30RMarkedSpinPrelift A) (b : M→M→ZMod 2)
    (cob : ∀ p q r x,x∈(A.chart p).source→x∈(A.chart q).source→x∈(A.chart r).source→
      F.defect p q r x=b q r+b p q+b p r) :
    ActualC30RMarkedSpinLift A := by
  let t := fun p q x=>actualSpinLiftSign (b p q) (F.lift p q x)
  have un (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
      nativeSpinQNorm (t p q x)=1 :=
    (actual_spin_lift_sign_preserves_physical_matrix _ _).1.trans (F.unit _ _ _ hp hq)
  have cyc (p q r x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
      (hr : x∈(A.chart r).source) : nativeSpinQProduct (t q r x) (t p q x)=t p r x := by
    have Q := F.defect_reads_physical_product hp hq hr
    have Z (z : ZMod 2) : z+z=0 := by
      rcases actual_mod_two_zero_or_one z with rfl|rfl
      · exact zero_add 0
      · decide
    unfold t
    rw [actual_spin_lift_sign_product,←Q,actual_spin_lift_sign_add,cob _ _ _ _ hp hq hr,
      ←add_assoc (b q r+b p q),Z,zero_add]
  have id (p x : M) (hp : x∈(A.chart p).source) : t p p x=actualSpinQOne :=
    actual_native_spin_unit_idempotent (t p p x) (un p p x hp hp) (cyc p p p x hp hp hp)
  refine { coframe := F.coframe
           coframeMetric := F.coframeMetric
           coframeSmooth := F.coframeSmooth
           lift := t
           unit := un
           identity := id
           reverse := ?_
           cocycle := cyc
           physical := ?_
           smoothScalar := ?_
           smoothVector := ?_ }
  · intro p q x hp hq
    exact actual_native_spin_unit_inverse_unique (t p q x) (t q p x) (un p q x hp hq)
      ((cyc p q p x hp hq hp).trans (id p x hp))
  · intro p q x hp hq
    unfold t
    rw [(actual_spin_lift_sign_preserves_physical_matrix _ _).2]
    exact F.physical _ _ _ hp hq
  · intro p q
    by_cases h : b p q=0
    · simpa [t,actualSpinLiftSign,h] using F.smoothScalar p q
    · simpa [t,actualSpinLiftSign,h] using (F.smoothScalar p q).neg
  · intro p q i
    by_cases h : b p q=0
    · simpa [t,actualSpinLiftSign,h] using F.smoothVector p q i
    · simpa [t,actualSpinLiftSign,h] using (F.smoothVector p q i).neg

#print axioms defect_true_marked_cocycle
#print axioms corrected_physical_marked_lift
end ActualC30RMarkedSpinPrelift
end
end EMClassification.Tod3.SpinClifford
