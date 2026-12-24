import TOD2_REALIZATION_MP_ACTUAL_FINITE_PHYSICAL_COLLARS_ARE_SEPARATED_R3
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_EXTERIOR_TRANSITION_READS_NATIVE_BOTH_R2
import TOD2_REALIZATION_ACTUAL_SIGNED_GLUE_SEPARATION_R5
import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_HAUSDORFF_R7
import TOD2_REALIZATION_ORIGINAL_COLLAR_GLUE_SECOND_COUNTABLE

/-! The genuine finite all-ingoing attachment of the same
Cartesian MP exterior has a Hausdorff, second-countable topology.
Only the actual marked puncture collars and their real overlaps
enter this glued space. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {k:ℕ}

abbrev mpActualFiniteIngoingTransitions
    (P:MPCenters k) (w:Fin k→ℝ) (p:∀i,0<w i) (n:KNUnitDirection)
    (sep:∀(i:Fin k) (r:ℝ),r∈Ioo (0:ℝ) (w i)→
      ∀n:KNUnitDirection,∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) :
    (i:Fin k)→OpenPartialHomeomorph (MPActualSignedCollar (w i)) P.actualMPExteriorOpen :=
  fun i=>P.mpActualSignedPhysicalExteriorTransition i 1 (w i) (p i) n (sep i)

theorem mp_actual_original_finite_ingoing_attachment_is_Hausdorff_and_second_countable
    (P:MPCenters k) (δ:ℝ) (D:∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖)
    (w:Fin k→ℝ) (p:∀i,0<w i) (W:∀i,w i≤δ) (n:KNUnitDirection)
    (sep:∀(i:Fin k) (r:ℝ),r∈Ioo (0:ℝ) (w i)→
      ∀n:KNUnitDirection,∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) :
    let e:=P.mpActualFiniteIngoingTransitions w p n sep
    T2Space (Space e)∧SecondCountableTopology (Space e) := by
  intro e
  refine ⟨original_collar_gluing_isHausdorff e ?_ ?_,original_glue_actual_second_countable e⟩
  · intro i c C x
    let r:=fun x:P.actualMPExteriorOpen=>mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection x.val)
    let q:=fun p:MPActualSignedCollar (w i)=>p.2.1.val
    have rx:0<r x:=(norm_MP_actual_ambient_radius_smooth_away _ _
      (P.actual_mp_exterior_in_original_spatial_model x i)).2
    have qc:q c≤0:=not_lt.mp C
    have Rc : Continuous r:=(mp_actual_physical_center_radius_continuous _).comp
      (normMPNativeSpatialProjection.continuous.comp continuous_subtype_val)
    have Qc : Continuous q:=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact original_collar_separates_actual_exterior_point (e i) r q x c rx qc Rc Qc
      (P.mp_actual_signed_exterior_transition_reads_same_physical_radius i 1 (w i) (p i) n (sep i))
  · intro i j IJ c b _ _
    apply original_collar_separates_distinct_ends (e i) (e j) c b
    exact P.mp_actual_original_attachment_open_targets_pairwise_disjoint δ D w W i j IJ

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mpActualFiniteIngoingTransitions
#print axioms EMClassification.MPCenters.mp_actual_original_finite_ingoing_attachment_is_Hausdorff_and_second_countable
