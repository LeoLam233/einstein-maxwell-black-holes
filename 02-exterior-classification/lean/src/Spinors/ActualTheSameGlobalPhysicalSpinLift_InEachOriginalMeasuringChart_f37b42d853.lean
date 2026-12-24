import integration_tod3.SpinActualTheSameOriginalSpinStructureHasOneSmoothReferenceInAnySimplyConnectedPhysicalCoordinate

/-! The same spin structure may be written in a second family of actual
physical coordinates. Compare each new chart to any overlapping old one.
Quotients of two comparisons do not depend on that old chart. The proofs
of smoothness fix an old chart only on a neighborhood of the overlap
point, and never differentiate a point-dependent atlas index. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Matrix Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15500000

variable {M : Type*} [TopologicalSpace M] {A B : ActualSpatialMetricAtlas M}

private theorem nativeRefQOneLeft (u : NativeSpinQuaternion) :
    nativeSpinQProduct actualSpinQOne u=u := by
  apply Prod.ext
  · simp [nativeSpinQProduct,actualSpinQOne,dot]
  · funext i
    fin_cases i <;> simp [nativeSpinQProduct,actualSpinQOne,cross3,Matrix.vecHead,Matrix.vecTail]

private theorem nativeRefQOneRight (u : NativeSpinQuaternion) :
    nativeSpinQProduct u actualSpinQOne=u := by
  apply Prod.ext
  · simp [nativeSpinQProduct,actualSpinQOne,dot]
  · funext i
    fin_cases i <;> simp [nativeSpinQProduct,actualSpinQOne,cross3,Matrix.vecHead,Matrix.vecTail]

private theorem nativeRefQLeftSolve (u a b : NativeSpinQuaternion)
    (na : nativeSpinQNorm a=1) (he : nativeSpinQProduct a u=b) :
    u=nativeSpinQProduct (nativeSpinQConj a) b := by
  rw [←he,←actual_spin_quaternion_product_assoc,(actual_native_spin_quaternion_action_unit_inverse a na).2]
  exact (nativeRefQOneLeft u).symm

structure ActualSpinComparisonInEachGenuinePhysicalCoordinate
    (F : ActualC30RMarkedSpinLift A) (B : ActualSpatialMetricAtlas M) where
  coframe : M→SpaceModel→SpinRealMatrix
  gram : ∀ p y,y∈(B.chart p).target→(coframe p y).transpose*coframe p y=B.metric p y
  coframeSmooth : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>coframe p y i j) (B.chart p).target
  Q : M→M→SpaceModel→NativeSpinQuaternion
  norm : ∀ p k x,x∈(B.chart p).source→x∈(A.chart k).source→nativeSpinQNorm (Q p k (B.chart p x))=1
  coherent : ∀ p i j x,x∈(B.chart p).source→x∈(A.chart i).source→x∈(A.chart j).source→
    nativeSpinQProduct (F.lift i j x) (Q p i (B.chart p x))=Q p j (B.chart p x)
  physical : ∀ p k x,x∈(B.chart p).source→x∈(A.chart k).source→
    F.coframe k (A.chart k x)*actualSpinAnnularDerivative (B.chart p) (A.chart k) (B.chart p x)=
      nativeSpinQMatrix (Q p k (B.chart p x))*coframe p (B.chart p x)
  qScalar : ∀ p k,ContDiffOn ℝ ∞ (fun y=>(Q p k y).1) (actualSpinAnnularChartOverlap (B.chart p) (A.chart k))
  qVector : ∀ p k i,ContDiffOn ℝ ∞ (fun y=>(Q p k y).2 i) (actualSpinAnnularChartOverlap (B.chart p) (A.chart k))
  forward : ∀ p k,ContDiffOn ℝ ∞ (actualSpinAnnularForward (B.chart p) (A.chart k))
    (actualSpinAnnularChartOverlap (B.chart p) (A.chart k))
  backward : ∀ p k,ContDiffOn ℝ ∞ (actualSpinAnnularForward (A.chart k) (B.chart p))
    (actualSpinAnnularChartOverlap (A.chart k) (B.chart p))

theorem actual_spin_same_physical_quaternions_give_a_global_lift_in_all_genuine_measuring_coordinates
    (F : ActualC30RMarkedSpinLift A) (D : ActualSpinComparisonInEachGenuinePhysicalCoordinate F B)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (B.transition p q) (B.spinOverlap p q)) :
    ∃ G : ActualC30RMarkedSpinLift B,
      G.coframe=D.coframe ∧
      ∀ p q k x,x∈(B.chart p).source→x∈(B.chart q).source→x∈(A.chart k).source→
        G.lift p q x=nativeSpinQProduct (nativeSpinQConj (D.Q q k (B.chart q x))) (D.Q p k (B.chart p x)) := by
  let R (p k x : M) := D.Q p k (B.chart p x)
  let T (p q k x : M) := nativeSpinQProduct (nativeSpinQConj (R q k x)) (R p k x)
  let L (p q x : M) := T p q x x
  have solving (p q k x : M) (hq : x∈(B.chart q).source) (hk : x∈(A.chart k).source) :
      nativeSpinQProduct (R q k x) (T p q k x)=R p k x := by
    unfold T
    rw [←actual_spin_quaternion_product_assoc,(actual_native_spin_quaternion_action_unit_inverse _ (D.norm q k x hq hk)).1,
      nativeRefQOneLeft]
  have ref (p q k x : M) (hp : x∈(B.chart p).source) (hq : x∈(B.chart q).source) (hk : x∈(A.chart k).source) :
      L p q x=T p q k x := by
    have a := D.coherent p x k x hp (A.memSource x) hk
    have b := D.coherent q x k x hq (A.memSource x) hk
    change nativeSpinQProduct (F.lift x k x) (R p x x)=R p k x at a
    change nativeSpinQProduct (F.lift x k x) (R q x x)=R q k x at b
    apply nativeRefQLeftSolve _ _ _ (D.norm q k x hq hk)
    change nativeSpinQProduct (R q k x) (L p q x)=R p k x
    rw [←b,actual_spin_quaternion_product_assoc]
    change nativeSpinQProduct (F.lift x k x) (nativeSpinQProduct (R q x x) (T p q x x))=R p k x
    rw [solving p q x x hq (A.memSource x),a]
  have mem (e a : OpenPartialHomeomorph M SpaceModel) (x : M) (he : x∈e.source) (ha : x∈a.source) :
      e x∈(actualSpinAnnularChartOverlap e a : Set SpaceModel) := by
    refine ⟨e.map_source he,?_⟩
    change e.symm (e x)∈a.source
    rwa [e.left_inv he]
  have df (p k x : M) (hp : x∈(B.chart p).source) (hk : x∈(A.chart k).source) :
      DifferentiableAt ℝ (actualSpinAnnularForward (B.chart p) (A.chart k)) (B.chart p x) := by
    have y := mem (B.chart p) (A.chart k) x hp hk
    exact ((D.forward p k _ y).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds y)).differentiableAt (by simp)
  have db (p k x : M) (hp : x∈(B.chart p).source) (hk : x∈(A.chart k).source) :
      DifferentiableAt ℝ (actualSpinAnnularForward (A.chart k) (B.chart p)) (A.chart k x) := by
    have y := mem (A.chart k) (B.chart p) x hk hp
    exact ((D.backward p k _ y).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds y)).differentiableAt (by simp)
  have physical (p q x : M) (hp : x∈(B.chart p).source) (hq : x∈(B.chart q).source) :
      D.coframe q (B.chart q x)*actualSpatialTransferMatrix (fderiv ℝ (B.transition p q) (B.chart p x))=
        nativeSpinQMatrix (L p q x)*D.coframe p (B.chart p x) := by
    let e := B.chart p
    let f := B.chart q
    let a := A.chart x
    let P := actualSpinAnnularDerivative e a (e x)
    let Q := actualSpinAnnularDerivative a f (a x)
    let J := actualSpinAnnularDerivative f a (f x)
    let F₀ := F.coframe x (a x)
    let Cp := D.coframe p (e x)
    let Cq := D.coframe q (f x)
    let M₁ := nativeSpinQMatrix (R p x x)
    let M₂ := nativeSpinQMatrix (R q x x)
    let M₂i := nativeSpinQMatrix (nativeSpinQConj (R q x x))
    have aa : x∈a.source := A.memSource x
    have pi : F₀*P=M₁*Cp := D.physical p x x hp aa
    have qi : F₀*J=M₂*Cq := D.physical q x x hq aa
    have d₁ : M₂i*M₂=1 := by
      change nativeSpinQMatrix (nativeSpinQConj (R q x x))*nativeSpinQMatrix (R q x x)=1
      rw [←actual_spin_quaternion_real_rotation_composes,
        (actual_native_spin_quaternion_action_unit_inverse _ (D.norm q x x hq aa)).2,
        actual_native_quaternion_matrix_one]
    have d₂ : J*Q=1 :=
      (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians f a x hq aa
        (df q x x hq aa) (db q x x hq aa)).2
    have chain : actualSpinAnnularDerivative e f (e x)=Q*P :=
      actual_spin_the_true_derivative_of_a_third_spatial_chart_composes_on_the_open_annular_overlap e a f x hp aa
        (df p x x hp aa) (db q x x hq aa)
    have bq : Cq*Q=M₂i*F₀ := by
      calc
        _=(M₂i*M₂*Cq)*Q := by rw [d₁,Matrix.one_mul]
        _=((M₂i*F₀)*J)*Q := by rw [Matrix.mul_assoc M₂i M₂ Cq,←qi,←Matrix.mul_assoc]
        _=_ := by rw [Matrix.mul_assoc (M₂i*F₀) J Q,d₂,Matrix.mul_one]
    change Cq*actualSpinAnnularDerivative e f (e x)=
      nativeSpinQMatrix (nativeSpinQProduct (nativeSpinQConj (R q x x)) (R p x x))*Cp
    rw [chain,←Matrix.mul_assoc,bq,Matrix.mul_assoc,pi,←Matrix.mul_assoc,actual_spin_quaternion_real_rotation_composes]
  have Lsmooth (p q : M) (y : SpaceModel) (hy : y∈(B.spinOverlap p q : Set SpaceModel)) :
      ContDiffAt ℝ ∞ (fun w=>(L p q ((B.chart p).symm w)).1) y ∧
      ∀ i,ContDiffAt ℝ ∞ (fun w=>(L p q ((B.chart p).symm w)).2 i) y := by
    let e := B.chart p
    let f := B.chart q
    let x := e.symm y
    let g := B.transition p q
    have ex : x∈e.source := e.map_target hy.1
    have fx : x∈f.source := hy.2
    have hp : y∈(actualSpinAnnularChartOverlap e (A.chart x) : Set SpaceModel) := ⟨hy.1,A.memSource x⟩
    have hq : g y∈(actualSpinAnnularChartOverlap f (A.chart x) : Set SpaceModel) := by
      change f x∈(actualSpinAnnularChartOverlap f (A.chart x) : Set SpaceModel)
      exact mem _ _ _ fx (A.memSource x)
    have Dg : ContDiffAt ℝ ∞ g y := (smooth p q _ hy).contDiffAt ((B.spinOverlap p q).isOpen.mem_nhds hy)
    have Rp₀ := (D.qScalar p x _ hp).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds hp)
    have Rp₁ (i : Ix3) := (D.qVector p x i _ hp).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds hp)
    have Rq₀ := ((D.qScalar q x _ hq).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds hq)).comp y Dg
    have Rq₁ (i : Ix3) := ((D.qVector q x i _ hq).contDiffAt ((actualSpinAnnularChartOverlap _ _).isOpen.mem_nhds hq)).comp y Dg
    let C (z : SpaceModel) := nativeSpinQConj (D.Q q x (g z))
    have C₀ : ContDiffAt ℝ ∞ (fun z=>(C z).1) y := Rq₀
    have C₁ (i : Ix3) : ContDiffAt ℝ ∞ (fun z=>(C z).2 i) y := (Rq₁ i).neg
    have aux := actual_spin_quaternion_product_of_two_smooth_fields_at C (D.Q p x) y C₀ C₁ Rp₀ Rp₁
    have equiv : (fun w=>L p q (e.symm w))=ᶠ[𝓝 y] fun w=>nativeSpinQProduct (C w) (D.Q p x w) := by
      filter_upwards [(B.spinOverlap p q).isOpen.eventually_mem hy,
        (actualSpinAnnularChartOverlap e (A.chart x)).isOpen.eventually_mem hp] with z hz ha
      rw [ref p q x (e.symm z) (e.map_target hz.1) hz.2 ha.2]
      change nativeSpinQProduct (C z) (D.Q p x (e (e.symm z)))=nativeSpinQProduct (C z) (D.Q p x z)
      rw [e.right_inv hz.1]
    exact ⟨aux.1.congr_of_eventuallyEq (equiv.fun_comp Prod.fst),
      fun i=>(aux.2 i).congr_of_eventuallyEq (equiv.fun_comp (fun v=>v.2 i))⟩
  let G : ActualC30RMarkedSpinLift B := {
    coframe := D.coframe
    coframeMetric := D.gram
    coframeSmooth := D.coframeSmooth
    lift := L
    unit := by
      intro p q x hp hq
      change nativeSpinQNorm (nativeSpinQProduct (nativeSpinQConj (R q x x)) (R p x x))=1
      rw [actual_spin_quaternion_norm_product,actual_native_quaternion_conj_norm,
        D.norm q x x hq (A.memSource x),D.norm p x x hp (A.memSource x),one_mul]
    identity := by
      intro p x hp
      exact (actual_native_spin_quaternion_action_unit_inverse _ (D.norm p x x hp (A.memSource x))).2
    reverse := by
      intro p q x hp hq
      have un : nativeSpinQNorm (L p q x)=1 := by
        change nativeSpinQNorm (nativeSpinQProduct (nativeSpinQConj (R q x x)) (R p x x))=1
        rw [actual_spin_quaternion_norm_product,actual_native_quaternion_conj_norm,
          D.norm q x x hq (A.memSource x),D.norm p x x hp (A.memSource x),one_mul]
      have prod : nativeSpinQProduct (L p q x) (L q p x)=actualSpinQOne := by
        change nativeSpinQProduct (nativeSpinQProduct (nativeSpinQConj (R q x x)) (R p x x))
          (T q p x x)=actualSpinQOne
        rw [actual_spin_quaternion_product_assoc (nativeSpinQConj (R q x x)),
          solving q p x x hp (A.memSource x)]
        exact (actual_native_spin_quaternion_action_unit_inverse _ (D.norm q x x hq (A.memSource x))).2
      exact (nativeRefQLeftSolve (L q p x) (L p q x) actualSpinQOne un prod).trans (nativeRefQOneRight _)
    cocycle := by
      intro p q r x _ hq _
      change nativeSpinQProduct (nativeSpinQProduct (nativeSpinQConj (R r x x)) (R q x x))
        (T p q x x)=nativeSpinQProduct (nativeSpinQConj (R r x x)) (R p x x)
      rw [actual_spin_quaternion_product_assoc (nativeSpinQConj (R r x x)),
        solving p q x x hq (A.memSource x)]
    physical := fun p q x hp hq=>physical p q x hp hq
    smoothScalar := fun p q y hy=>(Lsmooth p q y hy).1.contDiffWithinAt
    smoothVector := fun p q i y hy=>((Lsmooth p q y hy).2 i).contDiffWithinAt }
  exact ⟨G,rfl,ref⟩

#print axioms actual_spin_same_physical_quaternions_give_a_global_lift_in_all_genuine_measuring_coordinates
end
end EMClassification.Tod3.SpinObstruction