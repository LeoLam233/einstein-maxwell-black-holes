import integration_tod3.SpinActualMarkedDiracSmooth

/-! Fibre addition and real scalar multiplication of the true
physical spin bundle, independent of the chosen written frame.
The actual smooth compact test family is closed under usual
linear superposition. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def sectionAdd (F : ActualC30RMarkedSpinLift A) (s t : ∀ x,F.PhysicalFiber x) (x : M) : F.PhysicalFiber x :=
  let p : WrittenChart A x := ⟨x,A.memSource x⟩
  F.write p (F.read p (s x)+F.read p (t x))

def sectionScale (F : ActualC30RMarkedSpinLift A) (c : ℝ) (s : ∀ x,F.PhysicalFiber x) (x : M) :
    F.PhysicalFiber x :=
  let p : WrittenChart A x := ⟨x,A.memSource x⟩
  F.write p (c • F.read p (s x))

theorem read_sectionAdd (F : ActualC30RMarkedSpinLift A) (s t : ∀ x,F.PhysicalFiber x)
    {x : M} (p : WrittenChart A x) :
    F.read p (F.sectionAdd s t x)=F.read p (s x)+F.read p (t x) := by
  let q : WrittenChart A x := ⟨x,A.memSource x⟩
  let L := F.lift x p.val x
  change nativeSpinQAction L (F.read q (s x)+F.read q (t x))=_
  rw [F.read_actual_overlap q p (s x),F.read_actual_overlap q p (t x)]
  exact map_add (actualNativeQuaternionActionLinear L) _ _

theorem read_sectionScale (F : ActualC30RMarkedSpinLift A) (c : ℝ) (s : ∀ x,F.PhysicalFiber x)
    {x : M} (p : WrittenChart A x) :
    F.read p (F.sectionScale c s x)=c • F.read p (s x) := by
  let q : WrittenChart A x := ⟨x,A.memSource x⟩
  let L := F.lift x p.val x
  change nativeSpinQAction L (c • F.read q (s x))=_
  rw [F.read_actual_overlap q p (s x)]
  exact map_smul (actualNativeQuaternionActionLinear L) c _

theorem writtenSection_zero_in_target (F : ActualC30RMarkedSpinLift A) (p : M)
    {y : SpaceModel} (hy : y∈(A.chart p).target) :
    F.writtenSection F.realZero p y=0 := by
  unfold writtenSection
  rw [dite_eq_left hy]
  let c : WrittenChart A ((A.chart p).symm y) := ⟨p,(A.chart p).map_target hy⟩
  exact F.read_realZero c

theorem writtenSection_add_in_target (F : ActualC30RMarkedSpinLift A) (s t : ∀ x,F.PhysicalFiber x) (p : M)
    {y : SpaceModel} (hy : y∈(A.chart p).target) :
    F.writtenSection (F.sectionAdd s t) p y=F.writtenSection s p y+F.writtenSection t p y := by
  unfold writtenSection
  rw [dite_eq_left hy,dite_eq_left hy,dite_eq_left hy]
  let c : WrittenChart A ((A.chart p).symm y) := ⟨p,(A.chart p).map_target hy⟩
  exact F.read_sectionAdd s t c

theorem writtenSection_scale_in_target (F : ActualC30RMarkedSpinLift A) (c : ℝ)
    (s : ∀ x,F.PhysicalFiber x) (p : M) {y : SpaceModel} (hy : y∈(A.chart p).target) :
    F.writtenSection (F.sectionScale c s) p y=c • F.writtenSection s p y := by
  unfold writtenSection
  rw [dite_eq_left hy,dite_eq_left hy]
  let q : WrittenChart A ((A.chart p).symm y) := ⟨p,(A.chart p).map_target hy⟩
  exact F.read_sectionScale c s q

theorem physical_zero_smooth_compact (F : ActualC30RMarkedSpinLift A) :
    F.SmoothSection F.realZero ∧ IsCompact (F.sectionSupport F.realZero) := by
  constructor
  · intro p i
    exact (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(0:ℂ)) (A.chart p).target).congr
      (fun _ hy=>congrFun (F.writtenSection_zero_in_target p hy) i)
  · have E : {x | F.realZero x≠F.realZero x}=(∅ : Set M) := by ext x; simp
    unfold sectionSupport
    rw [E,closure_empty]
    exact isCompact_empty

theorem physical_add_smooth_compact
    (F : ActualC30RMarkedSpinLift A) {s t : ∀ x,F.PhysicalFiber x}
    (hs : F.SmoothSection s) (ht : F.SmoothSection t)
    (ks : IsCompact (F.sectionSupport s)) (kt : IsCompact (F.sectionSupport t)) :
    F.SmoothSection (F.sectionAdd s t) ∧ IsCompact (F.sectionSupport (F.sectionAdd s t)) := by
  constructor
  · intro p i
    exact ((hs p i).add (ht p i)).congr
      (fun _ hy=>congrFun (F.writtenSection_add_in_target s t p hy) i)
  · apply (ks.union kt).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x h
    by_contra r
    have S : s x=F.realZero x := not_ne_iff.mp (fun H=>r (Or.inl (subset_closure H)))
    have T : t x=F.realZero x := not_ne_iff.mp (fun H=>r (Or.inr (subset_closure H)))
    let c : WrittenChart A x := ⟨x,A.memSource x⟩
    have E : F.read c (F.sectionAdd s t x)=F.read c (F.realZero x) := by
      rw [F.read_sectionAdd s t c,S,T,F.read_realZero,add_zero]
    exact h ((F.chartEquiv c).injective E)

theorem physical_smul_smooth_compact
    (F : ActualC30RMarkedSpinLift A) {s : ∀ x,F.PhysicalFiber x} (c : ℝ)
    (hs : F.SmoothSection s) (ks : IsCompact (F.sectionSupport s)) :
    F.SmoothSection (F.sectionScale c s) ∧ IsCompact (F.sectionSupport (F.sectionScale c s)) := by
  constructor
  · intro p i
    exact ((hs p i).const_smul c).congr
      (fun _ hy=>congrFun (F.writtenSection_scale_in_target c s p hy) i)
  · apply ks.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x h
    by_contra r
    have S : s x=F.realZero x := not_ne_iff.mp (fun H=>r (subset_closure H))
    let q : WrittenChart A x := ⟨x,A.memSource x⟩
    have E : F.read q (F.sectionScale c s x)=F.read q (F.realZero x) := by
      rw [F.read_sectionScale c s q,S,F.read_realZero,smul_zero]
    exact h ((F.chartEquiv q).injective E)

#print axioms read_sectionAdd
#print axioms read_sectionScale
#print axioms physical_zero_smooth_compact
#print axioms physical_add_smooth_compact
#print axioms physical_smul_smooth_compact
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford