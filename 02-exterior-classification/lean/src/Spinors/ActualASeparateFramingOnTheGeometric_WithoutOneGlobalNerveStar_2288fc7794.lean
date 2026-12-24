import integration_tod3.SpinActualFullNativeBoundaryGenerationAndEdgeCorrectionFromThePhysicalCofaceListsOfTheMarkedCore

/- A single vertex-star of a genuine triangulated boundary sphere
need not contain that sphere. Use the physical reference coframe on
the whole collar, separate from the already selected small stars.
Quaternion reference comparisons live ONLY on each star/collar
intersection; a tetrahedral identity then cancels each boundary
charge without any global star or global spin structure. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

structure ActualSpinLocalReadOfIndependentCollarFrame (P:ActualC30RMarkedSpinPrelift A) where
  window:Set M
  op:IsOpen window
  reference:M→M→NativeSpinQuaternion
  continuous:∀p x,x∈window→x∈(A.chart p).source→ContinuousAt (reference p) x
  unit:∀p x,x∈window→x∈(A.chart p).source→nativeSpinQNorm (reference p x)=1
  reads:∀p q x,x∈window→x∈(A.chart p).source→x∈(A.chart q).source→
    nativeSpinQMatrix (P.lift p q x)*nativeSpinQMatrix (reference p x)=nativeSpinQMatrix (reference q x)

def actualSpinIndependentCollarEdgeCharge {P:ActualC30RMarkedSpinPrelift A}
    (C:ActualSpinLocalReadOfIndependentCollarFrame P) (p q x:M):ZMod 2:=
  actualNativeRelativeSpinSign (nativeSpinQProduct (P.lift p q x) (C.reference p x)) (C.reference q x)

theorem actual_spin_the_true_prelift_is_continuous_on_the_ambient_physical_overlap
    (P:ActualC30RMarkedSpinPrelift A) {p q x:M} (hp:x∈(A.chart p).source) (hq:x∈(A.chart q).source):
    ContinuousAt (P.lift p q) x := by
  let e:=A.chart p
  have h:e x∈A.spinOverlap p q:=⟨e.map_source hp,by change e.symm (e x)∈(A.chart q).source;rwa [e.left_inv hp]⟩
  have v:ContinuousAt ((fun z=>P.lift p q (e.symm z)) ∘ e) x:=(P.actual_prelift_continuousAt_written_chart h).comp (e.continuousAt hp)
  exact v.congr_of_eventuallyEq ((e.open_source.eventually_mem hp).mono (fun y hy=>by change P.lift p q y=P.lift p q (e.symm (e y));rw [e.left_inv hy]))

theorem actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant
    {P:ActualC30RMarkedSpinPrelift A} (C:ActualSpinLocalReadOfIndependentCollarFrame P)
    {p q x:M} (hx:x∈C.window) (hp:x∈(A.chart p).source) (hq:x∈(A.chart q).source) :
    nativeSpinQProduct (P.lift p q x) (C.reference p x)=actualSpinLiftSign (actualSpinIndependentCollarEdgeCharge C p q x) (C.reference q x) ∧
      actualSpinIndependentCollarEdgeCharge C p q=ᶠ[𝓝 x](fun _=>actualSpinIndependentCollarEdgeCharge C p q x) := by
  let f:=fun z=>nativeSpinQProduct (P.lift p q z) (C.reference p z)
  let g:=C.reference q
  have h (z:M) (cz:z∈C.window) (cp:z∈(A.chart p).source) (cq:z∈(A.chart q).source):
      nativeSpinQNorm (f z)=1 ∧ nativeSpinQNorm (g z)=1 ∧ nativeSpinQMatrix (f z)=nativeSpinQMatrix (g z):=by
    refine ⟨?_,C.unit _ _ cz cq,?_⟩
    · change nativeSpinQNorm (nativeSpinQProduct _ _)=1
      rw [actual_spin_quaternion_norm_product,P.unit _ _ _ cp cq,C.unit _ _ cz cp,one_mul]
    · change nativeSpinQMatrix (nativeSpinQProduct _ _)=_
      rw [actual_spin_quaternion_real_rotation_composes,C.reads p q z cz cp cq]
  obtain ⟨aa,bb,cc⟩:=h x hx hp hq
  have fc:=actual_native_spin_quaternion_product_continuousAt _ _ x (actual_spin_the_true_prelift_is_continuous_on_the_ambient_physical_overlap P hp hq) (C.continuous p x hx hp)
  refine ⟨(actual_native_relative_spin_sign_reads _ _ aa bb cc).2.symm,?_⟩
  apply actual_native_relative_spin_sign_locally_constant f g x (actual_quaternion_pair_continuous_at f g x fc (C.continuous q x hx hq))
  filter_upwards [C.op.eventually_mem hx,(A.chart p).open_source.eventually_mem hp,(A.chart q).open_source.eventually_mem hq] with z a b c using h z a b c

theorem actual_spin_the_one_measured_triple_quaternion_defect_is_a_coboundary_against_its_external_physical_collar_frame
    {P:ActualC30RMarkedSpinPrelift A} (C:ActualSpinLocalReadOfIndependentCollarFrame P)
    {p q r x:M} (hx:x∈C.window) (hp:x∈(A.chart p).source) (hq:x∈(A.chart q).source) (hr:x∈(A.chart r).source) :
    let b:=fun i j=>actualSpinIndependentCollarEdgeCharge C i j x
    P.defect p q r x=b q r+b p q+b p r := by
  intro b
  have e:=actual_native_three_lift_defect_cocycle (C.reference p x) (P.lift p q x) (P.lift q r x) (C.reference q x)
    (P.lift p r x) (C.reference r x) (C.unit r x hx hr) (b p q) (b q r) (P.defect p q r x) (b p r)
    (actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant C hx hp hq).1
    (actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant C hx hq hr).1
    (P.defect_reads_physical_product hp hq hr).symm
    (actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant C hx hp hr).1
  rw [add_comm (b q r) (b p q),e,add_assoc,ActualDualWalk.zmod_two_add_self,add_zero]

structure ActualSpinExternallyFramedBoundaryBook {F:Type*}
    (P:ActualC30RMarkedSpinPrelift A) (E:Type*) (tri:F→Fin 3→M) (point:F→M) where
  collar:ActualSpinLocalReadOfIndependentCollarFrame P
  edge:F→Fin 3→E
  pair:E→Fin 2→M
  edgePoint:E→M
  cell:F→Fin 3→Set M
  ordered:∀f i,pair (edge f i)=actualSpinOrientedTriangleEdges (tri f) i
  connected:∀f i,IsPreconnected (cell f i)
  shared:∀f i,point f∈cell f i ∧ edgePoint (edge f i)∈cell f i
  chart:∀f i x,x∈cell f i→x∈collar.window ∧ x∈(A.chart (pair (edge f i) 0)).source ∧ x∈(A.chart (pair (edge f i) 1)).source
  twice:(F×Fin 3)≃(E×Fin 2)
  mark:∀x,(twice x).1=edge x.1 x.2

theorem actual_spin_the_closed_physical_collar_face_cycle_has_zero_obstruction_using_its_own_external_frame
    {F E:Type*} [Fintype F] [Fintype E] (P:ActualC30RMarkedSpinPrelift A)
    (tri:F→Fin 3→M) (x:F→M) (C:ActualSpinExternallyFramedBoundaryBook P E tri x) :
    (∑f,P.defect (tri f 0) (tri f 1) (tri f 2) (x f))=0 := by
  let b:=fun p q y=>actualSpinIndependentCollarEdgeCharge C.collar p q y
  let charge:=fun e=>b (C.pair e 0) (C.pair e 1) (C.edgePoint e)
  have row (f:F):P.defect (tri f 0) (tri f 1) (tri f 2) (x f)=∑i:Fin 3,charge (C.edge f i):=by
    have rel (i:Fin 3):b (actualSpinOrientedTriangleEdges (tri f) i 0) (actualSpinOrientedTriangleEdges (tri f) i 1) (x f)=charge (C.edge f i):=by
      rw [←C.ordered]
      apply actual_discrete_charge_constant_on_true_connected_patch (C.cell f i) _ _ (C.connected f i) (C.shared f i).1 (C.shared f i).2
      intro z hz
      obtain ⟨w,p,q⟩:=C.chart f i z hz
      exact (actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant C.collar w p q).2
    have st (i:Fin 3) (j:Fin 2):x f∈(A.chart (actualSpinOrientedTriangleEdges (tri f) i j)).source:=by
      have h:=C.chart f i (x f) (C.shared f i).1
      rw [C.ordered] at h
      fin_cases j
      · exact h.2.1
      · exact h.2.2
    rw [Fin.sum_univ_three,←rel 0,←rel 1,←rel 2]
    exact actual_spin_the_one_measured_triple_quaternion_defect_is_a_coboundary_against_its_external_physical_collar_frame C.collar
      (C.chart f 0 (x f) (C.shared f 0).1).1 (st 1 0) (st 0 0) (st 0 1)
  calc
    _=∑f,∑i:Fin 3,charge (C.edge f i):=Finset.sum_congr rfl (fun f _=>row f)
    _=∑t:F×Fin 3,charge (C.edge t.1 t.2):=(Fintype.sum_prod_type (fun t:F×Fin 3=>charge (C.edge t.1 t.2))).symm
    _=∑t:E×Fin 2,charge t.1:=by simpa only [C.mark] using C.twice.sum_comp (fun t:E×Fin 2=>charge t.1)
    _=0:=by rw [Fintype.sum_prod_type];simp only [Fin.sum_univ_two,ActualDualWalk.zmod_two_add_self,Finset.sum_const_zero]

#print axioms actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant
#print axioms actual_spin_the_closed_physical_collar_face_cycle_has_zero_obstruction_using_its_own_external_frame
end
end EMClassification.Tod3.SpinObstruction