import integration_tod3.SpinActualTheOneWrittenSphericalCollarReceivesTheSameSmoothSpinLiftOnEveryOriginalChartWithoutAGoodCover
import integration_tod3.SpinActualNativeMetricLocalExtension

/-! Glue known physical spin lifts of the two actual interiors in an
already constructed metric double. Each real compact collar has one
common smooth coframe. The native spin comparison to it determines
every mixed transition, including on disconnected intersections.
At a triple meeting a collar all transitions are the quotients of
three comparisons to that collar, so their exact quaternion cocycle
does not assert simply connectedness of the double. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4 PairedGeometry SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

private theorem actual_spin_double_QOne_left (q : NativeSpinQuaternion) :
    nativeSpinQProduct actualSpinQOne q=q := by
  apply Prod.ext
  · simp [nativeSpinQProduct,actualSpinQOne,dot]
  · funext i
    fin_cases i <;> simp [nativeSpinQProduct,actualSpinQOne,cross3,Matrix.vecHead,Matrix.vecTail]

private theorem actual_spin_double_QOne_right (q : NativeSpinQuaternion) :
    nativeSpinQProduct q actualSpinQOne=q := by
  apply Prod.ext
  · simp [nativeSpinQProduct,actualSpinQOne,dot]
  · funext i
    fin_cases i <;> simp [nativeSpinQProduct,actualSpinQOne,cross3,Matrix.vecHead,Matrix.vecTail]

private theorem actual_spin_double_QOne_unit : nativeSpinQNorm actualSpinQOne=1 := by
  simp [nativeSpinQNorm,actualSpinQOne,dot]

private theorem actual_spin_double_QOne_conj : nativeSpinQConj actualSpinQOne=actualSpinQOne := by
  simp [nativeSpinQConj,actualSpinQOne]

private theorem actual_spin_double_quotient_cocycle (a b c : NativeSpinQuaternion) (u : nativeSpinQNorm b=1) :
    nativeSpinQProduct (nativeSpinQProduct c (nativeSpinQConj b)) (nativeSpinQProduct b (nativeSpinQConj a))=
      nativeSpinQProduct c (nativeSpinQConj a) := by
  have e : nativeSpinQProduct (nativeSpinQConj b) b=actualSpinQOne :=
    (actual_native_spin_quaternion_action_unit_inverse b u).2
  rw [actual_spin_quaternion_product_assoc c,←actual_spin_quaternion_product_assoc (nativeSpinQConj b),
    e,actual_spin_double_QOne_left]

private theorem actual_spin_double_use_same_reference (a b c : NativeSpinQuaternion)
    (u : nativeSpinQNorm a=1) (h : nativeSpinQProduct c a=b) :
    c=nativeSpinQProduct b (nativeSpinQConj a) := by
  rw [←h,actual_spin_quaternion_product_assoc,actual_native_quaternion_prod_conj,u]
  exact (actual_spin_double_QOne_right c).symm

variable {M I : Type*} [TopologicalSpace M]

structure ActualSpinDoubleMarkedComparisons (A : ActualSpatialMetricAtlas M) (I : Type*) where
  room : M→Bool⊕I
  side : Bool→Set M
  disjointSides : Disjoint (side false) (side true)
  sideSource : ∀ p b,room p=.inl b→(A.chart p).source⊆side b
  chart : I→OpenPartialHomeomorph M SpaceModel
  disjointCollars : Pairwise fun i j=>Disjoint (chart i).source (chart j).source
  chartRead : ∀ p i,room p=.inr i→A.chart p=chart i
  coframe : M→SpaceModel→SpinRealMatrix
  coframeMetric : ∀ p y,y∈(A.chart p).target→(coframe p y).transpose*coframe p y=A.metric p y
  coframeSmooth : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>coframe p y i j) (A.chart p).target
  collarCoframe : I→SpaceModel→SpinRealMatrix
  coframeRead : ∀ p i,room p=.inr i→coframe p=collarCoframe i
  half : Bool→M→M→M→NativeSpinQuaternion
  halfUnit : ∀ b p q x,room p=.inl b→ room q=.inl b→x∈(A.chart p).source→x∈(A.chart q).source→
    nativeSpinQNorm (half b p q x)=1
  halfId : ∀ b p x,room p=.inl b→x∈(A.chart p).source→half b p p x=actualSpinQOne
  halfCycle : ∀ b p q r x,room p=.inl b→ room q=.inl b→ room r=.inl b→
    x∈(A.chart p).source→x∈(A.chart q).source→x∈(A.chart r).source→
    nativeSpinQProduct (half b q r x) (half b p q x)=half b p r x
  halfPhysical : ∀ b p q x,room p=.inl b→ room q=.inl b→x∈(A.chart p).source→x∈(A.chart q).source→
    coframe q (A.chart q x)*actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=
      nativeSpinQMatrix (half b p q x)*coframe p (A.chart p x)
  halfSmooth : ∀ b p q,room p=.inl b→ room q=.inl b→
    ContDiffOn ℝ ∞ (fun y=>(half b p q ((A.chart p).symm y)).1) (A.spinOverlap p q) ∧
    ∀ i,ContDiffOn ℝ ∞ (fun y=>(half b p q ((A.chart p).symm y)).2 i) (A.spinOverlap p q)
  reference : I→M→M→NativeSpinQuaternion
  referenceUnit : ∀ i p b x,room p=.inl b→x∈(chart i).source→x∈(A.chart p).source→
    nativeSpinQNorm (reference i p x)=1
  referenceLaw : ∀ i b p q x,room p=.inl b→ room q=.inl b→
    x∈(chart i).source→x∈(A.chart p).source→x∈(A.chart q).source→
    nativeSpinQProduct (half b p q x) (reference i p x)=reference i q x
  referencePhysical : ∀ i p b x,room p=.inl b→x∈(chart i).source→x∈(A.chart p).source→
    let z := reference i p x
    let e := chart i
    let a := A.chart p
    coframe p (a x)*actualSpinAnnularDerivative e a (e x)=nativeSpinQMatrix z*collarCoframe i (e x) ∧
    collarCoframe i (e x)*actualSpinAnnularDerivative a e (a x)=nativeSpinQMatrix (nativeSpinQConj z)*coframe p (a x)
  referenceSmooth : ∀ i p b,room p=.inl b→
    let e := chart i
    let a := A.chart p
    (ContDiffOn ℝ ∞ (fun y=>(reference i p (e.symm y)).1) (actualSpinAnnularChartOverlap e a) ∧
      ∀ k,ContDiffOn ℝ ∞ (fun y=>(reference i p (e.symm y)).2 k) (actualSpinAnnularChartOverlap e a)) ∧
    (ContDiffOn ℝ ∞ (fun y=>(nativeSpinQConj (reference i p (a.symm y))).1) (actualSpinAnnularChartOverlap a e) ∧
      ∀ k,ContDiffOn ℝ ∞ (fun y=>(nativeSpinQConj (reference i p (a.symm y))).2 k) (actualSpinAnnularChartOverlap a e))

namespace ActualSpinDoubleMarkedComparisons

variable {A : ActualSpatialMetricAtlas M} (D : ActualSpinDoubleMarkedComparisons A I)

def seamComparison (i : I) (p x : M) : NativeSpinQuaternion :=
  match D.room p with
  | .inl _ => D.reference i p x
  | .inr _ => actualSpinQOne

def wholeLift (p q x : M) : NativeSpinQuaternion :=
  match D.room p,D.room q with
  | .inl b,.inl c => if b=c then D.half b p q x else actualSpinQOne
  | .inr i,.inl _ => D.reference i q x
  | .inl _,.inr i => nativeSpinQConj (D.reference i p x)
  | .inr _,.inr _ => actualSpinQOne

theorem seamComparison_unit (i : I) (p x : M) (hi : x∈(D.chart i).source) (hp : x∈(A.chart p).source) :
    nativeSpinQNorm (D.seamComparison i p x)=1 := by
  unfold seamComparison
  cases r : D.room p with
  | inl b => exact D.referenceUnit i p b x r hi hp
  | inr j => exact actual_spin_double_QOne_unit

private theorem side_same (D : ActualSpinDoubleMarkedComparisons A I) (p q x : M) (b c : Bool)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (bp : D.room p=.inl b) (cq : D.room q=.inl c) : b=c := by
  have l := D.sideSource p b bp hp
  have r := D.sideSource q c cq hq
  cases b <;> cases c
  · rfl
  · exact (Set.disjoint_left.mp D.disjointSides l r).elim
  · exact (Set.disjoint_left.mp D.disjointSides r l).elim
  · rfl

private theorem same_collar (D : ActualSpinDoubleMarkedComparisons A I) (p q x : M) (i j : I)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (a : D.room p=.inr i) (b : D.room q=.inr j) : i=j := by
  rw [D.chartRead p i a] at hp
  rw [D.chartRead q j b] at hq
  by_contra h
  exact Set.disjoint_left.mp (D.disjointCollars h) hp hq

theorem wholeLift_unit (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    nativeSpinQNorm (D.wholeLift p q x)=1 := by
  cases a : D.room p with
  | inl b =>
    cases c : D.room q with
    | inl d =>
      have e := D.side_same p q x b d hp hq a c
      simpa only [wholeLift,a,c,ite_eq_left e] using D.halfUnit b p q x a (e.symm ▸ c) hp hq
    | inr j =>
      have h := D.referenceUnit j p b x a (D.chartRead q j c ▸ hq) hp
      simpa only [wholeLift,a,c,actual_native_quaternion_conj_norm] using h
  | inr i =>
    cases c : D.room q with
    | inl b =>
      simpa only [wholeLift,a,c] using D.referenceUnit i q b x c (D.chartRead p i a ▸ hp) hq
    | inr j => simpa only [wholeLift,a,c] using actual_spin_double_QOne_unit

theorem wholeLift_id (p x : M) (hp : x∈(A.chart p).source) :
    D.wholeLift p p x=actualSpinQOne := by
  cases a : D.room p with
  | inl b => simpa only [wholeLift,a,ite_eq_left rfl,ite_eq_left True.intro] using D.halfId b p x a hp
  | inr i => simp only [wholeLift,a]

theorem wholeLift_on_seam (i : I) (p q x : M) (hx : x∈(D.chart i).source)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    D.wholeLift p q x=nativeSpinQProduct (D.seamComparison i q x) (nativeSpinQConj (D.seamComparison i p x)) := by
  have hit (p : M) (a : x∈(A.chart p).source) (j : I) (b : D.room p=.inr j) : i=j := by
    by_contra n
    exact Set.disjoint_left.mp (D.disjointCollars n) hx (D.chartRead p j b ▸ a)
  cases hp' : D.room p with
  | inl b =>
    cases hq' : D.room q with
    | inl c =>
      have e := D.side_same p q x b c hp hq hp' hq'
      have R := D.referenceLaw i b p q x hp' (e.symm ▸ hq') hx hp hq
      simpa only [wholeLift,seamComparison,hp',hq',ite_eq_left e] using
        actual_spin_double_use_same_reference _ _ _ (D.referenceUnit i p b x hp' hx hp) R
    | inr j =>
      have e := hit q hq j hq'
      subst j
      simp only [wholeLift,seamComparison,hp',hq',actual_spin_double_QOne_left]
  | inr j =>
    have e := hit p hp j hp'
    subst j
    cases hq' : D.room q with
    | inl b =>
      simp only [wholeLift,seamComparison,hp',hq',actual_spin_double_QOne_conj,actual_spin_double_QOne_right]
    | inr k =>
      simp only [wholeLift,seamComparison,hp',hq',actual_spin_double_QOne_conj,actual_spin_double_QOne_right]

theorem wholeLift_cocycle (p q r x : M)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source) :
    nativeSpinQProduct (D.wholeLift q r x) (D.wholeLift p q x)=D.wholeLift p r x := by
  have seam (i : I) (h : x∈(D.chart i).source) :
      nativeSpinQProduct (D.wholeLift q r x) (D.wholeLift p q x)=D.wholeLift p r x := by
    rw [D.wholeLift_on_seam i q r x h hq hr,D.wholeLift_on_seam i p q x h hp hq,
      D.wholeLift_on_seam i p r x h hp hr]
    exact actual_spin_double_quotient_cocycle _ _ _ (D.seamComparison_unit i q x h hq)
  cases a : D.room p with
  | inr i => exact seam i (D.chartRead p i a ▸ hp)
  | inl b =>
    cases c : D.room q with
    | inr i => exact seam i (D.chartRead q i c ▸ hq)
    | inl d =>
      cases e : D.room r with
      | inr i => exact seam i (D.chartRead r i e ▸ hr)
      | inl f =>
        have u := D.side_same p q x b d hp hq a c
        have v := D.side_same p r x b f hp hr a e
        subst d
        subst f
        simpa only [wholeLift,a,c,e,ite_eq_left rfl,ite_eq_left True.intro] using D.halfCycle b p q r x a c e hp hq hr

theorem wholeLift_reverse (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    D.wholeLift q p x=nativeSpinQConj (D.wholeLift p q x) := by
  have h := D.wholeLift_cocycle q p q x hq hp hq
  rw [D.wholeLift_id q x hq] at h
  let a := D.wholeLift p q x
  let b := D.wholeLift q p x
  have e : nativeSpinQProduct (nativeSpinQConj a) a=actualSpinQOne :=
    (actual_native_spin_quaternion_action_unit_inverse a (D.wholeLift_unit p q x hp hq)).2
  change nativeSpinQProduct a b=actualSpinQOne at h
  change b=nativeSpinQConj a
  calc
    b=nativeSpinQProduct (nativeSpinQProduct (nativeSpinQConj a) a) b := by
      rw [e,actual_spin_double_QOne_left]
    _=nativeSpinQProduct (nativeSpinQConj a) (nativeSpinQProduct a b) :=
      actual_spin_quaternion_product_assoc _ _ _
    _=nativeSpinQConj a := by rw [h,actual_spin_double_QOne_right]

theorem wholeLift_physical (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    D.coframe q (A.chart q x)*actualSpatialTransferMatrix (fderiv ℝ (A.transition p q) (A.chart p x))=
      nativeSpinQMatrix (D.wholeLift p q x)*D.coframe p (A.chart p x) := by
  cases a : D.room p with
  | inl b =>
    cases c : D.room q with
    | inl d =>
      have e := D.side_same p q x b d hp hq a c
      simpa only [wholeLift,a,c,ite_eq_left e] using D.halfPhysical b p q x a (e.symm ▸ c) hp hq
    | inr j =>
      have h := (D.referencePhysical j p b x a (D.chartRead q j c ▸ hq) hp).2
      change D.coframe q (A.chart q x)*actualSpinAnnularDerivative (A.chart p) (A.chart q) (A.chart p x)=_
      rw [wholeLift,a,c,D.chartRead q j c,D.coframeRead q j c]
      exact h
  | inr i =>
    cases c : D.room q with
    | inl b =>
      have h := (D.referencePhysical i q b x c (D.chartRead p i a ▸ hp) hq).1
      change D.coframe q (A.chart q x)*actualSpinAnnularDerivative (A.chart p) (A.chart q) (A.chart p x)=_
      rw [wholeLift,a,c,D.chartRead p i a,D.coframeRead p i a]
      exact h
    | inr j =>
      have e := D.same_collar p q x i j hp hq a c
      subst j
      have e' : A.chart q=A.chart p := (D.chartRead q i c).trans (D.chartRead p i a).symm
      have E : A.transition p q=ᶠ[𝓝 (A.chart p x)] (id : SpaceModel→SpaceModel) :=
        ((A.chart p).open_target.eventually_mem ((A.chart p).map_source hp)).mono (fun y hy=>by
          change A.chart q ((A.chart p).symm y)=y
          rw [e',(A.chart p).right_inv hy])
      have J : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
        ext i j
        rw [actual_spatial_transfer_axis]
        simp [endUnitAxis,Matrix.one_apply,eq_comm]
      rw [wholeLift,a,c,E.fderiv_eq,fderiv_id,J,actual_native_quaternion_matrix_one,
        Matrix.mul_one,Matrix.one_mul,e',D.coframeRead p i a,D.coframeRead q i c]

theorem wholeLift_smooth (p q : M) :
    ContDiffOn ℝ ∞ (fun y=>(D.wholeLift p q ((A.chart p).symm y)).1) (A.spinOverlap p q) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun y=>(D.wholeLift p q ((A.chart p).symm y)).2 i) (A.spinOverlap p q) := by
  cases a : D.room p with
  | inl b =>
    cases c : D.room q with
    | inl d =>
      by_cases e : b=d
      · simpa only [wholeLift,a,c,ite_eq_left e] using D.halfSmooth b p q a (e.symm ▸ c)
      · simp only [wholeLift,a,c,ite_eq_right e]
        exact ⟨contDiffOn_const,fun _=>contDiffOn_const⟩
    | inr j =>
      have h := (D.referenceSmooth j p b a).2
      simpa only [wholeLift,a,c,ActualSpatialMetricAtlas.spinOverlap,actualSpinAnnularChartOverlap,
        D.chartRead q j c] using h
  | inr i =>
    cases c : D.room q with
    | inl b =>
      have h := (D.referenceSmooth i q b c).1
      simpa only [wholeLift,a,c,ActualSpatialMetricAtlas.spinOverlap,actualSpinAnnularChartOverlap,
        D.chartRead p i a] using h
    | inr j =>
      simp only [wholeLift,a,c]
      exact ⟨contDiffOn_const,fun _=>contDiffOn_const⟩

def actualSamePhysicalSpinLiftOnTheConstructedDouble :
    ActualC30RMarkedSpinLift A where
  coframe := D.coframe
  coframeMetric := D.coframeMetric
  coframeSmooth := D.coframeSmooth
  lift := D.wholeLift
  unit := D.wholeLift_unit
  identity := D.wholeLift_id
  reverse := D.wholeLift_reverse
  cocycle := D.wholeLift_cocycle
  physical := D.wholeLift_physical
  smoothScalar := fun p q=>(D.wholeLift_smooth p q).1
  smoothVector := fun p q=>(D.wholeLift_smooth p q).2

#print axioms wholeLift_cocycle
#print axioms actualSamePhysicalSpinLiftOnTheConstructedDouble
end ActualSpinDoubleMarkedComparisons
end
end EMClassification.Tod3.SpinClifford
