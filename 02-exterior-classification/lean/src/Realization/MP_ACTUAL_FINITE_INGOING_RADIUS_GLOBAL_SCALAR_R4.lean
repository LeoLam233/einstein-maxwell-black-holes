import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_ORIGINAL_ATLAS_TOPOLOGY_R2
import TOD2_REALIZATION_ACTUAL_FINITE_RADIUS_MINIMUM_FOR_GLUE_R3

/-! A single genuine positive exterior marker agrees with the
native signed radius on every one of the physical MP attachments.
This is used only as an actual global sign separator, not as
a replacement for the independent smooth collar clocks. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {k:ℕ}

theorem mp_actual_one_exterior_radius_reads_each_genuine_ingoing_overlap
    (P:MPCenters k) (δ:ℝ) (D:∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖)
    (δ₁:δ≤1) (w:Fin k→ℝ) (p:∀i,0<w i) (W:∀i,w i≤δ) (n:KNUnitDirection)
    (sep:∀(i:Fin k) (r:ℝ),r∈Ioo (0:ℝ) (w i)→
      ∀n:KNUnitDirection,∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) :
    let e:=P.mpActualFiniteIngoingTransitions w p n sep
    ∃f:P.actualMPExteriorOpen→ℝ, Continuous f∧(∀x,0<f x) ∧
      ∀i (c:MPActualSignedCollar (w i)),c∈(e i).source→f (e i c)=c.2.1.val := by
  intro e
  let f (i:Fin k) (x:P.actualMPExteriorOpen) :=
    mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection x.val)
  let L:=List.ofFn (fun i:Fin k=>i)
  let R:=actualFiniteClampedRadius f L
  have Fc (i:Fin k):Continuous (f i):=(mp_actual_physical_center_radius_continuous _).comp
    (normMPNativeSpatialProjection.continuous.comp continuous_subtype_val)
  have Fp (i:Fin k) (x:P.actualMPExteriorOpen):0<f i x:=
    (norm_MP_actual_ambient_radius_smooth_away _ _
      (P.actual_mp_exterior_in_original_spatial_model x i)).2
  have CC := actual_finite_clamped_radius_is_continuous_and_positive f Fc Fp L
  refine ⟨R,CC.1,CC.2,fun i c C=>?_⟩
  let x:=e i c
  have J : f i x=c.2.1.val :=
    P.mp_actual_signed_exterior_transition_reads_same_physical_radius i 1 (w i) (p i) n (sep i) c C
  have inI : f i x<δ:=by rw [J];exact c.2.1.property.2.trans_le (W i)
  have other (j:Fin k) (IJ:i≠j):δ≤f j x := by
    by_contra! B
    have dis := P.mp_actual_original_attachment_open_targets_pairwise_disjoint δ D
      (fun _:Fin k=>δ) (fun _=>le_rfl) i j IJ
    rw [Set.disjoint_left] at dis
    exact dis inI B
  have hL:i∈L := by
    apply List.mem_ofFn.mpr
    exact ⟨i,rfl⟩
  have minEq := actual_finite_clamped_radius_reads_same_smallest_native_child f L x i hL
    (inI.le.trans δ₁) (fun j _=>by
      by_cases eq:i=j
      · rw [eq]
      · exact inI.le.trans (other j eq))
  exact minEq.trans J

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_one_exterior_radius_reads_each_genuine_ingoing_overlap
