import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2
import integration_tod3.RecoveryActualRoundExteriorDevelopment

/-! An actual sphere lifting theorem already proved from its two stereographic
charts, followed by the genuine covering homotopy lift, replaces every far-end
Jacobian estimate in the sheet count. No a priori simple connectivity instance,
smooth spherical pole, oriented frame or singleton fibre is a premise. -/
namespace EMClassification.Tod3.Recovery
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem kn_actual_a_single_true_sphere_lift_and_the_radial_continuation_produce_a_global_two_sided_inverse_in_the_connected_cover
    {B Z:Type*} [TopologicalSpace B] [TopologicalSpace Z] [PreconnectedSpace B]
    (f:B→Z) (cov:IsCoveringMap f) (i:ActualEndUnitSphere→Z) (ic:Continuous i)
    (a:ActualEndUnitSphere) (u:B) (onSphere:f u=i a)
    (n:Z→ActualEndUnitSphere) (nc:Continuous n)
    (H:C(unitInterval×Z,Z)) (first:∀z,H (0,z)=i (n z)) (last:∀z,H (1,z)=z) :
    ∃e:B≃ₜZ,∀x,e x=f x:=by
  obtain ⟨g,gc,law,_⟩:=actualCover_unit_sphere_lift f cov i ic a u onSphere
  let g₀:C(Z,B):=⟨g∘n,gc.comp nc⟩
  have start (z:Z):H (0,z)=f (g₀ z):=(first z).trans (congrFun law (n z)).symm
  let L:=cov.liftHomotopy H g₀ start
  let s:=fun z:Z=>L (1,z)
  have sc:Continuous s:=L.continuous.comp (continuous_const.prodMk continuous_id)
  have sec (z:Z):f (s z)=z:=(congrFun (cov.liftHomotopy_lifts H g₀ start) (1,z)).trans (last z)
  let base:=s (f u)
  have fix:s (f base)=base:=congrArg s (sec (f u))
  have same:(s∘f)=(id:B→B):=cov.eq_of_comp_eq (sc.comp cov.isLocalHomeomorph.continuous)
    continuous_id (funext (fun x=>sec (f x))) base fix
  have left:LeftInverse s f:=fun x=>congrFun same x
  let eqv:B≃Z:=⟨f,s,left,sec⟩
  exact ⟨eqv.toHomeomorphOfContinuousOpen cov.isLocalHomeomorph.continuous cov.isLocalHomeomorph.isOpenMap,fun _=>rfl⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_true_sphere_lift_and_the_radial_continuation_produce_a_global_two_sided_inverse_in_the_connected_cover
