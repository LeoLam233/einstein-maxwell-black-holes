import integration_tod3.SpinActualSameCoframeCollarUniqueness
import integration_tod3.SpinActualSphericalProductSignCover
import integration_tod3.SpinActualTheActualSeparateSphericalCollarCreatesItsOwnOrientedReferenceWithoutATensorFrameAssumption

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6650000
variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_a_true_global_lift_has_zero_actual_triple_defect_in_all_orders
    (F:ActualC30RMarkedSpinLift A) {p q r x:M} (hp:x∈(A.chart p).source) (hq:x∈(A.chart q).source) (hr:x∈(A.chart r).source):
    F.asPhysicalPrelift.defect p q r x=0:=by
  have e:=F.asPhysicalPrelift.defect_reads_physical_product hp hq hr
  change actualSpinLiftSign _ (F.lift p r x)=nativeSpinQProduct (F.lift q r x) (F.lift p q x) at e
  rw [F.cocycle p q r x hp hq hr] at e
  exact actual_spin_lift_sign_injective _ (F.unit p r x hp hr) (e.trans (show actualSpinLiftSign (0:ZMod 2) (F.lift p r x)=F.lift p r x from ite_eq_left rfl).symm)

theorem actual_spin_the_external_spherical_frame_really_extends_the_global_native_spin_lift_with_locally_constant_signs_in_every_old_star
    (F:ActualC30RMarkedSpinLift A) (C:ActualTopologicalProductCollar M ActualEndUnitSphere) (base:C.U)
    (B:ActualSpinLocalReadOfIndependentCollarFrame F.asPhysicalPrelift) (window:B.window=(C.U:Set M)) :
    ∃q:M→C.U→ZMod 2,
      (∀p x,x.val∈(A.chart p).source→q p=ᶠ[𝓝 x] fun _=>q p x) ∧
      (∀p r x,x.val∈(A.chart p).source→x.val∈(A.chart r).source→q r x=q p x+actualSpinIndependentCollarEdgeCharge B p r x.val) ∧
      let R:=fun p (x:C.U)=>actualSpinLiftSign (q p x) (B.reference p x.val)
      (∀p x,x.val∈(A.chart p).source→nativeSpinQNorm (R p x)=1 ∧ nativeSpinQMatrix (R p x)=nativeSpinQMatrix (B.reference p x.val)) ∧
      ∀p r x,x.val∈(A.chart p).source→x.val∈(A.chart r).source→nativeSpinQProduct (F.lift p r x.val) (R p x)=R r x:=by
  let charge:=actualSpinIndependentCollarEdgeCharge B
  have inWindow (x:C.U):x.val∈B.window:=window ▸ x.property
  have tri {p q r:M} {x:C.U} (hp:x.val∈(A.chart p).source) (hq:x.val∈(A.chart q).source) (hr:x.val∈(A.chart r).source):charge p q x.val+charge q r x.val=charge p r x.val:=by
    have b:=actual_spin_the_one_measured_triple_quaternion_defect_is_a_coboundary_against_its_external_physical_collar_frame B (inWindow x) hp hq hr
    dsimp only at b
    rw [actual_spin_a_true_global_lift_has_zero_actual_triple_defect_in_all_orders F hp hq hr] at b
    change 0=charge q r x.val+charge p q x.val+charge p r x.val at b
    calc charge p q x.val+charge q r x.val = (charge q r x.val+charge p q x.val+charge p r x.val)+charge p r x.val:=by rw [add_assoc,ActualDualWalk.zmod_two_add_self,add_zero,add_comm]
      _=charge p r x.val:=by rw [←b,zero_add]
  have lc {p q:M} {x:C.U} (hp:x.val∈(A.chart p).source) (hq:x.val∈(A.chart q).source):
      (fun z:C.U=>charge p q z.val)=ᶠ[𝓝 x] fun _=>charge p q x.val:=
    (actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant B (inWindow x) hp hq).2.comp_tendsto continuous_subtype_val.continuousAt
  let U:M→Set C.U:=fun p=>(Subtype.val:C.U→M) ⁻¹' (A.chart p).source
  have uo (p:M):IsOpen (U p):=(A.chart p).open_source.preimage continuous_subtype_val
  let E:ActualSignCocycleCover C.U:={
    U:=fun a=>U a.val
    open_U:=fun a=>uo a.val
    mem_U:=fun a=>A.memSource a.val
    sign:=fun a c x=>charge a.val c.val x.val
    localSign:=fun _ _ _ h=>lc h.1 h.2
    self:=fun a x h=>by
      have z:=tri (x:=x) (p:=a.val) (q:=a.val) (r:=a.val) h h h
      exact add_left_cancel (show charge a.val a.val x.val+charge a.val a.val x.val=charge a.val a.val x.val+0 from z.trans (add_zero _).symm)
    cycle:=fun _ _ _ _ hp hq hr=>tri hp hq hr }
  obtain ⟨a,al,glue⟩:=C.actual_same_spherical_spin_seam_signs_gauge_off E base
  let q:=fun p (x:C.U)=>a x x+charge x.val p x.val
  have fixed (k x:C.U) (p:M) (hk:x∈U k.val) (hp:x∈U p):q p x=a k x+charge k.val p x.val:=by
    have ax:=glue k x x ⟨hk,A.memSource x.val⟩
    change a x x-a k x=charge k.val x.val x.val at ax
    have ar:a x x=a k x+charge k.val x.val x.val:=by rw [←ax];abel
    change a x x+charge x.val p x.val=_
    rw [ar,add_assoc,tri hk (A.memSource x.val) hp]
  have localq (p:M) (x:C.U) (hp:x∈U p): q p=ᶠ[𝓝 x] fun _=>q p x:=by
    have hx:x∈U x.val:=A.memSource x.val
    filter_upwards [(uo x.val).eventually_mem hx,(uo p).eventually_mem hp,al x x hx,lc hx hp] with z hk hz ha he
    rw [fixed x z p hk hz,ha,he,←fixed x x p hx hp]
  have eq (p r:M) (x:C.U) (hp:x∈U p) (hr:x∈U r):q r x=q p x+charge p r x.val:=by
    change a x x+charge x.val r x.val=(a x x+charge x.val p x.val)+charge p r x.val
    rw [add_assoc,tri (A.memSource x.val) hp hr]
  refine ⟨q,localq,eq,?_,?_⟩
  · intro p x hp
    have aux:=actual_spin_lift_sign_preserves_physical_matrix (q p x) (B.reference p x.val)
    exact ⟨aux.1.trans (B.unit p x.val (inWindow x) hp),aux.2⟩
  · intro p r x hp hr
    change nativeSpinQProduct (F.lift p r x.val) (actualSpinLiftSign (q p x) (B.reference p x.val))=actualSpinLiftSign (q r x) (B.reference r x.val)
    have a:=actual_spin_lift_sign_product (0:ZMod 2) (q p x) (F.lift p r x.val) (B.reference p x.val)
    rw [show actualSpinLiftSign (0:ZMod 2) (F.lift p r x.val)=F.lift p r x.val from ite_eq_left rfl,zero_add] at a
    have b:= (actual_spin_true_edge_sign_for_a_separate_collar_reference_reads_the_same_product_and_is_locally_constant B (inWindow x) hp hr).1
    change nativeSpinQProduct (F.lift p r x.val) (B.reference p x.val)=actualSpinLiftSign (charge p r x.val) (B.reference r x.val) at b
    rw [a,b,actual_spin_lift_sign_add,←eq p r x hp hr]

#print axioms actual_spin_the_external_spherical_frame_really_extends_the_global_native_spin_lift_with_locally_constant_signs_in_every_old_star
end
end EMClassification.Tod3.SpinObstruction