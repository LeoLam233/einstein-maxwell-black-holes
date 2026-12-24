import integration_tod3.SpinActualBarycentricCommonStarsOnARealCoreAreContractible

namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {M J:Type*} [TopologicalSpace M] [Fintype J] [DecidableEq J]

def actualSpinPhysicalOpenStar (K:Set (Finset J)) (e:M≃ₜactualSpinBarycentricUnderlying K)
    (t:Finset J) : Set M := {x|∀i∈t,0<(e x).val i}

def actualSpinWrittenPhysicalStarEquiv (K:Set (Finset J)) (e:M≃ₜactualSpinBarycentricUnderlying K)
    (t:Finset J) : actualSpinPhysicalOpenStar K e t ≃ₜ actualSpinBarycentricCommonStar K t := by
  let X:=actualSpinPhysicalOpenStar K e t
  let Y:=actualSpinBarycentricCommonStar K t
  let f:X→Y:=fun x=>⟨(e x.val).val,(e x.val).property,x.property⟩
  let j:Y→actualSpinBarycentricUnderlying K:=fun y=>⟨y.val,y.property.1⟩
  have jv (y:Y) : (j y).val=y.val:=rfl
  have hj (y:Y) : e.symm (j y)∈X:=by
    change ∀i∈t,0<(e (e.symm (j y))).val i
    rw [e.apply_symm_apply,jv]
    exact y.property.2
  let g:Y→X:=fun y=>⟨e.symm (j y),hj y⟩
  have cf:Continuous f:=by
    exact (continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val:Continuous (Subtype.val:X→M)))).subtype_mk _
  have cj:Continuous j:=by exact (continuous_subtype_val:Continuous (Subtype.val:Y→J→ℝ)).subtype_mk _
  have cg:Continuous g:=by exact (e.symm.continuous.comp cj).subtype_mk _
  have left:LeftInverse g f:=by intro x;exact Subtype.ext (e.symm_apply_apply x.val)
  have right:RightInverse g f:=by
    intro y;apply Subtype.ext
    change (e (e.symm (j y))).val=y.val
    rw [e.apply_symm_apply,jv]
  exact { toFun:=f,invFun:=g,left_inv:=left,right_inv:=right,continuous_toFun:=cf,continuous_invFun:=cg }

theorem actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible
    (K:Set (Finset J)) (e:M≃ₜactualSpinBarycentricUnderlying K) (t:Finset J)
    (ht:t.Nonempty) (h:(actualSpinPhysicalOpenStar K e t).Nonempty) :
    IsOpen (actualSpinPhysicalOpenStar K e t) ∧ ContractibleSpace (actualSpinPhysicalOpenStar K e t) ∧
      SimplyConnectedSpace (actualSpinPhysicalOpenStar K e t) ∧
      ∃z:actualSpinPhysicalOpenStar K e t,(e z.val).val=actualSpinPhysicalFaceBarycenter t := by
  let U:=actualSpinPhysicalOpenStar K e t
  let H:=actualSpinWrittenPhysicalStarEquiv K e t
  obtain ⟨x,hx⟩:=h
  have hw:(actualSpinBarycentricCommonStar K t).Nonempty:=⟨(H ⟨x,hx⟩).val,(H ⟨x,hx⟩).property⟩
  obtain ⟨c,_,contract,_⟩:=actual_spin_the_open_star_of_every_real_barycentric_face_is_contractible K t ht hw
  let _ : ContractibleSpace (actualSpinBarycentricCommonStar K t):=contract
  let _ : ContractibleSpace U:=H.contractibleSpace
  have op:IsOpen U:=by
    have eu:U=⋂i∈t,{p:M|0<(e p).val i}:=by ext p;simp [U,actualSpinPhysicalOpenStar]
    rw [eu]
    exact isOpen_biInter_finset fun i _=>isOpen_lt continuous_const ((continuous_apply i).comp (continuous_subtype_val.comp e.continuous))
  let z:=H.symm ⟨actualSpinPhysicalFaceBarycenter t,c⟩
  have value:=congrArg (fun q:actualSpinBarycentricCommonStar K t=>q.val) (H.apply_symm_apply ⟨actualSpinPhysicalFaceBarycenter t,c⟩)
  exact ⟨op,inferInstance,inferInstance,z,value⟩

#print axioms actualSpinWrittenPhysicalStarEquiv
#print axioms actual_spin_barycentric_registration_makes_the_actual_physical_star_open_and_contractible
end
end EMClassification.Tod3.SpinObstruction