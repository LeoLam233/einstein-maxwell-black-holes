import integration_tod3.SpinActualNativePhysicalFibre
import integration_tod3.SpinActualPhysicalDefectCocycle

/-! Genuine local physical lifts and their Čech correction. This is
the interface of the topological argument: connected true triple
overlaps have a single mod-two sign; a coboundary for these signs
produces the physical spinor fibers without changing the coframe or
its actual coordinate change. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_spin_lift_relative_sign_constant_on_connected_overlap
    {X : Type*} [TopologicalSpace X] {U : Set X} (K : IsPreconnected U)
    (q p : X→NativeSpinQuaternion)
    (C : ContinuousOn (fun y=>actualNativeQuaternionPair (q y) (p y)) U)
    (phys : ∀ y∈U,nativeSpinQNorm (q y)=1 ∧ nativeSpinQNorm (p y)=1 ∧
      nativeSpinQMatrix (q y)=nativeSpinQMatrix (p y))
    {x y : X} (hx : x∈U) (hy : y∈U) :
    actualNativeRelativeSpinSign (q x) (p x)=actualNativeRelativeSpinSign (q y) (p y) := by
  let f := fun x=>actualNativeQuaternionPair (q x) (p x)
  have vals (x : X) (h : x∈U) : f x=1 ∨ f x= -1 :=
    (actual_native_relative_spin_sign_reads _ _ (phys x h).1 (phys x h).2.1 (phys x h).2.2).1
  have connected : IsPreconnected (f '' U) := K.image f C
  have cov : f '' U⊆Iio (0:ℝ) ∪ Ioi (0:ℝ) := by
    rintro _ ⟨t,ht,rfl⟩
    rcases vals t ht with H|H
    · right
      rw [mem_Ioi,H]
      exact (zero_lt_one : (0:ℝ)<1)
    · left
      rw [mem_Iio,H]
      exact neg_lt_zero.mpr (zero_lt_one : (0:ℝ)<1)
  have nseg (a b : X) (ha : a∈U) (hb : b∈U) (hₐ : f a= -1) (hᵦ : f b=1) : False := by
    have A : ((f '' U)∩Iio (0:ℝ)).Nonempty := ⟨f a,⟨a,ha,rfl⟩,by rw [mem_Iio,hₐ]; exact neg_lt_zero.mpr zero_lt_one⟩
    have B : ((f '' U)∩Ioi (0:ℝ)).Nonempty := ⟨f b,⟨b,hb,rfl⟩,by rw [mem_Ioi,hᵦ]; exact zero_lt_one⟩
    obtain ⟨_,_,l,r⟩ := connected _ _ isOpen_Iio isOpen_Ioi cov A B
    exact (not_lt_of_ge ((mem_Ioi.mp r).le)) (mem_Iio.mp l)
  suffices f x=f y by
    unfold actualNativeRelativeSpinSign
    rw [show actualNativeQuaternionPair (q x) (p x)=actualNativeQuaternionPair (q y) (p y) from this]
  rcases vals x hx with A|A <;> rcases vals y hy with B|B
  · exact A.trans B.symm
  · exact (nseg y x hy hx B A).elim
  · exact (nseg x y hx hy A B).elim
  · exact A.trans B.symm

theorem actual_spin_lift_sign_preserves_physical_matrix (z : ZMod 2) (q : NativeSpinQuaternion) :
    nativeSpinQNorm (actualSpinLiftSign z q)=nativeSpinQNorm q ∧
      nativeSpinQMatrix (actualSpinLiftSign z q)=nativeSpinQMatrix q := by
  by_cases h : z=0
  · rw [show actualSpinLiftSign z q=q from ite_eq_left h]
    exact ⟨rfl,rfl⟩
  rw [show actualSpinLiftSign z q= -q from ite_eq_right h]
  constructor
  · unfold nativeSpinQNorm
    spin_components
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [nativeSpinQMatrix,nativeSpinQRotate,cross3,Matrix.one_apply] <;> spin_components

theorem actual_spin_lift_sign_commutes_conjugation (z : ZMod 2) (q : NativeSpinQuaternion) :
    actualSpinLiftSign z (nativeSpinQConj q)=nativeSpinQConj (actualSpinLiftSign z q) := by
  by_cases h : z=0
  · simp only [actualSpinLiftSign,h,ite_true]
  · simp only [actualSpinLiftSign,h,ite_false]
    exact Prod.ext rfl (by simp [nativeSpinQConj])

variable {M : Type*} [TopologicalSpace M]

structure ActualC30RPhysicalSpinPrelift (A : ActualSpatialMetricAtlas M) where
  lift : M→M→M→NativeSpinQuaternion
  unit : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→nativeSpinQNorm (lift p q x)=1
  identity : ∀ p x,x∈(A.chart p).source→lift p p x=actualSpinQOne
  reverse : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
    lift q p x=nativeSpinQConj (lift p q x)
  physical : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
    actualSpinCoframe (A.metric q (A.chart q x))*
      actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=
      nativeSpinQMatrix (lift p q x)*actualSpinCoframe (A.metric p (A.chart p x))
  smoothScalar : ∀ p q,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).1)
    ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)
  smoothVector : ∀ p q i,ContDiffOn ℝ ∞ (fun y=>(lift p q ((A.chart p).symm y)).2 i)
    ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source)

def ActualC30RPhysicalSpinPrelift.defect {A : ActualSpatialMetricAtlas M}
    (F : ActualC30RPhysicalSpinPrelift A) (p q r x : M) : ZMod 2 :=
  actualNativeRelativeSpinSign (nativeSpinQProduct (F.lift q r x) (F.lift p q x)) (F.lift p r x)

theorem ActualC30RPhysicalSpinPrelift.defect_reads_product {A : ActualSpatialMetricAtlas M}
    (F : ActualC30RPhysicalSpinPrelift A) {p q r x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source)
    (up : IsUnit (actualSpinCoframe (A.metric p (A.chart p x))).det) :
    actualSpinLiftSign (F.defect p q r x) (F.lift p r x)=nativeSpinQProduct (F.lift q r x) (F.lift p q x) :=
  (A.physical_spin_lift_defect_is_only_relative_sign hp hq hr _ _ _ up _ _ _
      (F.unit _ _ _ hp hq) (F.unit _ _ _ hq hr) (F.unit _ _ _ hp hr)
      (F.physical _ _ _ hp hq) (F.physical _ _ _ hq hr) (F.physical _ _ _ hp hr)).2.2

theorem ActualC30RPhysicalSpinPrelift.defect_cocycle_from_same_physical_frames
    {A : ActualSpatialMetricAtlas M} (F : ActualC30RPhysicalSpinPrelift A) {p q r s x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (hr : x∈(A.chart r).source) (hs : x∈(A.chart s).source)
    (up : IsUnit (actualSpinCoframe (A.metric p (A.chart p x))).det)
    (uq : IsUnit (actualSpinCoframe (A.metric q (A.chart q x))).det) :
    F.defect p q r x+F.defect p r s x=F.defect q r s x+F.defect p q s x :=
  actual_native_three_lift_defect_cocycle _ _ _ _ _ _ (F.unit _ _ _ hp hs) _ _ _ _
    (F.defect_reads_product hp hq hr up).symm (F.defect_reads_product hp hr hs up).symm
    (F.defect_reads_product hq hr hs uq).symm (F.defect_reads_product hp hq hs up).symm

def ActualC30RPhysicalSpinPrelift.true_corrected_lift {A : ActualSpatialMetricAtlas M}
    (F : ActualC30RPhysicalSpinPrelift A)
    (unitFrame : ∀ p x,x∈(A.chart p).source→IsUnit (actualSpinCoframe (A.metric p (A.chart p x))).det)
    (b : M→M→ZMod 2) (diag : ∀ p,b p p=0) (rev : ∀ p q,b p q=b q p)
    (cob : ∀ p q r x,x∈(A.chart p).source→x∈(A.chart q).source→x∈(A.chart r).source→
      F.defect p q r x=b q r+b p q+b p r) :
    ActualC30RPhysicalSpinLift A := by
  let t := fun p q x=>actualSpinLiftSign (b p q) (F.lift p q x)
  refine { lift := t
           unit := ?_
           identity := ?_
           reverse := ?_
           cocycle := ?_
           physical := ?_
           smoothScalar := ?_
           smoothVector := ?_ }
  · intro p q x hp hq
    exact (actual_spin_lift_sign_preserves_physical_matrix _ _).1.trans (F.unit _ _ _ hp hq)
  · intro p x hp
    unfold t
    rw [diag,show actualSpinLiftSign 0 (F.lift p p x)=F.lift p p x from ite_eq_left rfl,F.identity _ _ hp]
  · intro p q x hp hq
    unfold t
    rw [←rev p q,F.reverse _ _ _ hp hq,actual_spin_lift_sign_commutes_conjugation]
  · intro p q r x hp hq hr
    have Q := F.defect_reads_product hp hq hr (unitFrame _ _ hp)
    have Z (z : ZMod 2) : z+z=0 := by
      rcases actual_mod_two_zero_or_one z with rfl|rfl
      · exact zero_add 0
      · decide
    unfold t
    rw [actual_spin_lift_sign_product,←Q,actual_spin_lift_sign_add,cob _ _ _ _ hp hq hr,
      ←add_assoc (b q r+b p q),Z,zero_add]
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

#print axioms actual_spin_lift_relative_sign_constant_on_connected_overlap
#print axioms ActualC30RPhysicalSpinPrelift.defect_cocycle_from_same_physical_frames
#print axioms ActualC30RPhysicalSpinPrelift.true_corrected_lift
end
end EMClassification.Tod3.SpinClifford
