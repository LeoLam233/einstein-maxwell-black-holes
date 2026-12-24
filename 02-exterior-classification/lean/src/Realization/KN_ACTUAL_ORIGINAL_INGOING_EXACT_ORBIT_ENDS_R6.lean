import TOD2_REALIZATION_KN_ACTUAL_ONLY_INGOING_GLUED_COMPLETE_SMOOTH_TIME_R2
import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4
import TOD2_REALIZATION_ACTUAL_COMPLETE_CYLINDER_TOPOLOGICAL_ENDS_R3
import TOD2_REALIZATION_ACTUAL_TOPOLOGICAL_ENDS_NATIVE_HOMEOMORPH_R2
import TOD2_REALIZATION_ACTUAL_OPEN_EMBEDDING_RANGE_HOMEOMORPH_R3
import TOD2_REALIZATION_ACTUAL_STATIONARY_PRODUCT_ORBIT_HOMEOMORPH_R4

/-! The two literal original KN stationary orbit ends. The radial
homeomorphism uses the actual r-r_+ and the global full sphere. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace Topology ConverseGlue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

def knActualNativeRadialLogHomeomorph (P:Parameters) : Ioi (outer P)≃ₜℝ where
  toFun r:=Real.log (r.val-outer P)
  invFun x:=⟨outer P+Real.exp x,lt_add_of_pos_right _ (Real.exp_pos x)⟩
  left_inv r:=by
    apply Subtype.ext
    change outer P+Real.exp (Real.log (r.val-outer P))=r.val
    rw [Real.exp_log (sub_pos.mpr r.property)]
    ring
  right_inv x:=by
    change Real.log (outer P+Real.exp x-outer P)=x
    rw [add_sub_cancel_left,Real.log_exp]
  continuous_toFun:=by
    apply continuous_iff_continuousAt.mpr
    intro r
    have C : Continuous (fun x:Ioi (outer P)=>x.val-outer P):=continuous_subtype_val.sub continuous_const
    let u : Ioi (outer P)→ℝ := fun x=>x.val-outer P
    have D : ContinuousAt Real.log (u r):=Real.continuousAt_log (sub_pos.mpr r.property).ne'
    have F : ContinuousAt u r:=C.continuousAt
    exact D.comp F
  continuous_invFun:=(continuous_const.add Real.continuous_exp).subtype_mk _

def knActualOriginalOnlyIngoingStationaryFlow
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    StationaryFlow (KNOriginalOnlyIngoingAttachedSpace P lo hi hl hh) where
  eval:=knOriginalOnlyIngoingStationaryShift P lo hi hl hh
  zero x:=(kn_actual_ingoing_glued_stationary_all_real_group P lo hi hl hh 0 0 x).1
  add t s x:=by
    rw [add_comm t s]
    exact (kn_actual_ingoing_glued_stationary_all_real_group P lo hi hl hh t s x).2.symm

theorem kn_actual_ingoing_original_stationary_quotient_has_two_literal_ends
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let D:=range (exteriorIncl e)
    let φ:=knActualOriginalOnlyIngoingStationaryFlow P lo hi hl hh
    Nonempty (Bool≃TopologicalEnd (OrbitSpace φ D)) := by
  intro e D φ
  let S:=Ioi (outer P)×KNUnitDirection
  let _ : CompactSpace KNUnitDirection:=kn_actual_unit_direction_true_compact_space
  let _ : ConnectedSpace KNUnitDirection:=kn_actual_native_unit_direction_is_connected
  let H : (ℝ×S)≃ₜD := originalActualOpenEmbeddingRangeHomeomorph
    (exteriorIncl e) (original_exterior_openEmbedding e)
  have shift (t:ℝ) (x:ℝ×S):φ.eval t (H x).val=(H (t+x.1,x.2)).val := by
    change knOriginalOnlyIngoingStationaryShift P lo hi hl hh t (exteriorIncl e x)=
      exteriorIncl e (t+x.1,x.2)
    rw [kn_actual_ingoing_glued_stationary_reads_exterior]
    exact congrArg (exteriorIncl e) (Prod.ext (add_comm x.1 t) rfl)
  let o:=actualOriginalStationaryProductOrbitHomeomorph φ D H shift
  let J : S≃ₜℝ×KNUnitDirection :=
    (knActualNativeRadialLogHomeomorph P).prodCongr (Homeomorph.refl KNUnitDirection)
  obtain ⟨L,_⟩:=actual_complete_real_cylinder_has_two_literal_ends KNUnitDirection
  exact ⟨L.trans (actualOriginalTopologicalEndsEquivOfNativeHomeo (o.trans J).symm)⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualNativeRadialLogHomeomorph
#print axioms EMClassification.KNConverse.knActualOriginalOnlyIngoingStationaryFlow
#print axioms EMClassification.KNConverse.kn_actual_ingoing_original_stationary_quotient_has_two_literal_ends
