import integration_tod3.SpinActualFiniteStarMarkingProducesPhysicalGoodIntersectionsAndGenuineFaceSamples
import Mathlib.Topology.Homotopy.Equiv

/-! A compact triangulated core is not the whole noncompact exterior.
Extend its chart marks constantly in the outgoing collar coordinate.
A physical deformation retract that preserves the clipped core point
then restricts to every marked open star, retaining contractibility on
the full exterior, including arbitrarily far down its ends. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators unitInterval ContinuousMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

def actualSpinPhysicalCutoffRetractRestrictsToItsOwnMarkedWindows {X Y:Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (r:C(X,Y)) (i:C(Y,X))
    (right:∀y,r (i y)=y) (F:(ContinuousMap.id X).Homotopy (i.comp r))
    (fixed:∀t x,r (F (t,x))=r x) (U:Set Y) : (r ⁻¹' U)≃ₕU := by
  let W:=r ⁻¹' U
  let rr:C(W,U):=⟨fun x=>⟨r x.val,x.property⟩,(r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ii:C(U,W):=⟨fun y=>⟨i y.val,show r (i y.val)∈U from (right y.val).symm ▸ y.property⟩,
    (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H:(ContinuousMap.id W).Homotopy (ii.comp rr):={
    toFun:=fun a=>⟨F (a.1,a.2.val),show r (F (a.1,a.2.val))∈U from (fixed a.1 a.2.val).symm ▸ a.2.property⟩
    continuous_toFun:=(F.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left:=fun x=>Subtype.ext (F.map_zero_left x.val)
    map_one_left:=fun x=>Subtype.ext (F.map_one_left x.val)}
  refine {toFun:=rr,invFun:=ii,left_inv:=⟨H.symm⟩,right_inv:=?_}
  have eq:rr.comp ii=ContinuousMap.id U:=by ext y;exact right y.val
  rw [eq]

theorem actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior
    {X C J:Type*} [TopologicalSpace X] [TopologicalSpace C] [Fintype J] [DecidableEq J]
    (r:ContinuousMap X C) (i:ContinuousMap C X) (right:∀y,r (i y)=y) (F:(ContinuousMap.id X).Homotopy (i.comp r))
    (fixed:∀t x,r (F (t,x))=r x) (K:Set (Finset J)) (e:C≃ₜactualSpinBarycentricUnderlying K)
    (t:Finset J) (ht:t.Nonempty) :
    let A:=actualSpinPhysicalOpenStar K e t
    let U:=r ⁻¹' A
    U.Nonempty → IsOpen U ∧ ContractibleSpace U ∧ SimplyConnectedSpace U ∧
      ∃x:U,(e (r x.val)).val=actualSpinPhysicalFaceBarycenter t := by
  intro A U h
  obtain ⟨x,hx⟩:=h
  have hh:A.Nonempty:=⟨r x,hx⟩
  obtain ⟨op,contract,_,c,cc⟩:=actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible K e t ht hh
  let _ : ContractibleSpace A:=contract
  let _ : ContractibleSpace U:=(actualSpinPhysicalCutoffRetractRestrictsToItsOwnMarkedWindows r i right F fixed A).contractibleSpace
  have inU:i c.val∈U:=show r (i c.val)∈A from (right c.val).symm ▸ c.property
  exact ⟨op.preimage r.continuous,inferInstance,inferInstance,⟨i c.val,inU⟩,by simpa only [right] using cc⟩

#print axioms actualSpinPhysicalCutoffRetractRestrictsToItsOwnMarkedWindows
#print axioms actual_spin_marked_barycentric_stars_stay_genuine_good_domains_on_the_full_noncompact_collared_exterior
end
end EMClassification.Tod3.SpinObstruction
