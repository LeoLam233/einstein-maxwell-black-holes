import TOD2_FORWARD_KN_ACTUAL_THE_SAME_GLOBAL_FLOW_MOVES_ONLY_THE_BOYER_LINDQUIST_CLOCK_M21
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_MARKED_OUTER_AND_ONE_INNER_END_R4

/-! Exact topological original orbit quotient, not just a count of the
ends of a separately constructed KN model. Its radial label is the
radius of the very same public (g,T,F) chart. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_same_matched_original_orbit_is_its_genuine_arbitrary_radial_and_sky_pair
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ)
    (C:ActualKNForwardMatchedPair H p α θ) (α0:α≠0) :
    ∃e:OrbitSpace H.flow H.outside≃ₜ(Ioi (outer p.toPhysicalConverse)×KNUnitDirection),
      ∀x:H.outside,(e (Quotient.mk (orbitSetoid H.flow H.outside) x)).1.val=(C.toFun x.val).2.1 ∧
        knActualNativeSphereHomeomorph (e (Quotient.mk (orbitSetoid H.flow H.outside) x)).2=(C.toFun x.val).2.2 := by
  let K:=p.toPhysicalConverse
  let Y:=Ioi (outer K)×KNUnitDirection
  let V:=knActualPublishedKNOpen p
  have fwd:MapsTo C.toFun H.outside (KNregion p):=fun x X=>(C.read x X).choose
  let F:H.outside≃ₜV :=
    { toFun:=fun y=>⟨C.toFun y.val,fwd y.property⟩
      invFun:=fun z=>⟨C.invFun z.val,C.mapsInv z.property⟩
      left_inv:=fun y=>Subtype.ext (C.left_inv y.property)
      right_inv:=fun z=>Subtype.ext (C.right_inv z.property)
      continuous_toFun:=(continuousOn_iff_continuous_domRestrict.mp C.smooth.continuousOn).subtype_mk _
      continuous_invFun:=(continuousOn_iff_continuous_domRestrict.mp C.inv_smooth.continuousOn).subtype_mk _ }
  let tr:ℝ≃ₜℝ :=
    { toFun:=fun s=>s/α
      invFun:=fun s=>s*α
      left_inv:=fun s=>div_mul_cancel₀ s α0
      right_inv:=fun s=>mul_div_cancel_right₀ s α0
      continuous_toFun:=continuous_id.div_const _
      continuous_invFun:=continuous_id.mul continuous_const }
  let b:=knActualPublishedBLRead p
  let A:(ℝ×Y)≃ₜH.outside:=((tr.prodCongr (Homeomorph.refl Y)).trans b).trans F.symm
  have cr (y:ℝ×Y):C.toFun (A y).val=(y.1/α,y.2.1.val,knActualNativeSphereHomeomorph y.2.2):=
    C.right_inv (b (y.1/α,y.2)).property
  have shift (t:ℝ) (y:ℝ×Y):H.flow.eval t (A y).val=(A (t+y.1,y.2)).val:=by
    have l:=C.left_inv (H.outside_stationary t (A y).property)
    have e:C.toFun (H.flow.eval t (A y).val)=C.toFun (A (t+y.1,y.2)).val:=by
      rw [p.kn_actual_matched_BL_chart_translates_the_clock_and_preserves_every_physical_radius_and_direction H α θ C α0 (A y).val (A y).property t,cr,cr]
      apply Prod.ext
      · change y.1/α+t/α=(t+y.1)/α
        ring
      · rfl
    exact l.symm.trans ((congrArg C.invFun e).trans (C.left_inv (A (t+y.1,y.2)).property))
  let e:=actualOriginalStationaryProductOrbitHomeomorph H.flow H.outside A shift
  refine ⟨e,fun x=>?_⟩
  change ((A.symm x).2.1.val=(C.toFun x.val).2.1) ∧
    knActualNativeSphereHomeomorph (A.symm x).2.2=(C.toFun x.val).2.2
  exact ⟨rfl,knActualNativeSphereHomeomorph.apply_symm_apply _⟩

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_same_matched_original_orbit_is_its_genuine_arbitrary_radial_and_sky_pair
