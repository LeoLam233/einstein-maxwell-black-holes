import TOD2_FORWARD_RN_ACTUAL_SINGLE_LABEL_TRANSLATION_IDENTIFIES_THE_ORIGINAL_WHOLE_PUNCTURED_REGIONS_M21

/-! Translation is on the actual matched document, both directions.
The same original physical point and the entire inverse differential are
therefore available for transfer of g, T and F without another chart. -/
namespace EMClassification.MPCenters
open Set Function ConverseGlue KNConverse
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

def mpActualCenteredExtremeRNMatchChart (P:MPCenters 1) (D:Set M) (C:ChartDiffeo D (MPregion P)) :
    ChartDiffeo D (knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse:Set E) := by
  let b:=P.mpActualSingleWrittenCenter
  have fwd (x:E) (X:x∈MPregion P):x-b∈knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse:=by
    apply (P.mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior (x-b)).1
    simpa [b] using X
  have back (x:E) (X:x∈knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse):x+b∈MPregion P:=
    (P.mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior x).2 X
  have t:ContMDiff STModel STModel ∞ (fun x:E=>x-b):=contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)
  have s:ContMDiff STModel STModel ∞ (fun x:E=>x+b):=contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  refine
    { toFun:=fun y=>C.toFun y-b
      invFun:=fun z=>C.invFun (z+b)
      mapsTo:=fun _ h=>fwd _ (C.mapsTo h)
      mapsInv:=fun _ h=>C.mapsInv (back _ h)
      smooth:=t.comp_contMDiffOn C.smooth
      inv_smooth:=C.inv_smooth.comp s.contMDiffOn (fun _ h=>back _ h)
      left_inv:=?_
      right_inv:=?_ }
  · intro y Y
    change C.invFun (C.toFun y-b+b)=y
    rw [sub_add_cancel,C.left_inv Y]
  · intro z Z
    change C.toFun (C.invFun (z+b))-b=z
    rw [C.right_inv (back z Z),add_sub_cancel_right]

theorem mp_actual_centered_extreme_inverse_map_has_the_true_translated_original_full_Jacobian
    (P:MPCenters 1) (D:Set M) (C:ChartDiffeo D (MPregion P))
    (z:knActualShiftedFourCartesianOpen P.mpActualExtremeRN.toPhysicalConverse) :
    let w:=z.val+P.mpActualSingleWrittenCenter
    let K:=P.mpActualCenteredExtremeRNMatchChart D C
    K.invFun z.val=C.invFun w ∧ mfderiv STModel STModel K.invFun z.val=mfderiv STModel STModel C.invFun w := by
  intro w K
  refine ⟨rfl,?_⟩
  let addc:=fun y:E=>y+P.mpActualSingleWrittenCenter
  have W:w∈MPregion P:=(P.mp_actual_single_pole_translated_exterior_is_the_full_true_extreme_KN_native_exterior z.val).2 z.property
  have Op:IsOpen (MPregion P):=P.mp_actual_published_region_is_same_native_Cartesian_exterior ▸ P.actualMPExteriorOpen.isOpen
  have dC:MDifferentiableAt STModel STModel C.invFun w:=(C.inv_smooth.contMDiffAt (Op.mem_nhds W)).mdifferentiableAt (by simp)
  have da:HasFDerivAt addc (ContinuousLinearMap.id ℝ E) z.val:=(hasFDerivAt_id z.val).add_const _
  have ma:MDifferentiableAt STModel STModel addc z.val:=mdifferentiableAt_iff_differentiableAt.mpr da.differentiableAt
  change mfderiv STModel STModel (C.invFun∘addc) z.val=_
  have dC':MDifferentiableAt STModel STModel C.invFun (addc z.val):=dC
  have da0:mfderiv STModel STModel addc z.val=ContinuousLinearMap.id ℝ E:=mfderiv_eq_fderiv.trans da.fderiv
  calc
    _=(mfderiv STModel STModel C.invFun (addc z.val)).comp (mfderiv STModel STModel addc z.val):=mfderiv_comp z.val dC' ma
    _=mfderiv STModel STModel C.invFun w:=by rw [da0];rfl

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_centered_extreme_inverse_map_has_the_true_translated_original_full_Jacobian
