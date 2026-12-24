import TOD2_REALIZATION_MP_ACTUAL_SIGNED_COLLAR_NATIVE_OPEN_TRANSITION_R4

/-! Read the actual partial homeomorphism, in both directions,
directly on its physical open source/target. These are point
formulas for the old Cartesian exterior and the actual sphere,
not another unrelated overlap. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {k:ℕ}

theorem mp_actual_signed_exterior_transition_reads_same_forward_physical_point
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ∀c∈e.source,(e c).val=actualMPAssembleCartesian
      (c.1-ε*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) c.2.1.val,
        P.actualMPBlowupPosition i c.2.1.val c.2.2.val) := by
  classical
  intro e c C
  let s:=mpActualSignedCollarPositivePart δ
  let t:=P.mpActualOriginalCenterNearExterior i δ
  let H:=P.mpActualOriginalPositiveCollarHomeomorph i ε δ sep
  let L:=mpActualPositivePartReadsSamePhysicalRadialBand δ d
  let a:MPActualPositiveCollar δ:=(0,⟨δ/2,⟨half_pos d,half_lt_self d⟩⟩,n)
  have C₀:c∈s:=C
  change (if h:c∈s then ((L.trans H) ⟨c,h⟩).val else (H a).val).val=_
  rw [dite_eq_left C₀]
  rfl

theorem mp_actual_signed_exterior_transition_reads_same_inverse_physical_point
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ∀x∈e.target,
      let y:=normMPNativeSpatialProjection x.val
      let r:=mpActualAmbientRadius (P.center i) y
      let v:=mpActualSamePuncturedDirection (P.center i) ⟨y,P.actual_mp_exterior_in_original_spatial_model x i⟩
      (e.symm x).1=axisRead 0 x.val+ε*mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) r∧
      (e.symm x).2.1.val=r∧(e.symm x).2.2=v := by
  classical
  intro e x X y r v
  let s:=mpActualSignedCollarPositivePart δ
  let t:=P.mpActualOriginalCenterNearExterior i δ
  let H:=P.mpActualOriginalPositiveCollarHomeomorph i ε δ sep
  let L:=mpActualPositivePartReadsSamePhysicalRadialBand δ d
  let a:MPActualSignedCollar δ:=(0,⟨0,⟨neg_lt_zero.mpr d,d⟩⟩,n)
  have X₀:x∈t:=X
  have eQ : e.symm x=(if h:x∈t then ((L.trans H).symm ⟨x,h⟩).val else a):=rfl
  rw [eQ,dite_eq_left X₀]
  exact ⟨rfl,rfl,rfl⟩

theorem mp_actual_signed_exterior_transition_reads_same_physical_radius
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    ∀c∈e.source,mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection (e c).val)=c.2.1.val := by
  intro e c C
  have hs : 0<c.2.1.val:=C
  rw [P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i ε δ d n sep c C,
    (actual_mp_assemble_cartesian_reads_both_true_coordinates _).2]
  exact mp_actual_Euclidean_radius_of_true_positive_radial_blowup (P.center i) c.2.1.val hs.le c.2.2

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_exterior_transition_reads_same_forward_physical_point
#print axioms EMClassification.MPCenters.mp_actual_signed_exterior_transition_reads_same_inverse_physical_point
#print axioms EMClassification.MPCenters.mp_actual_signed_exterior_transition_reads_same_physical_radius
