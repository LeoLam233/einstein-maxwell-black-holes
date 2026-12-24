import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_FINITE_CUT_WIDTH_PRODUCTION_R2
import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_OBSERVER_PHYSICAL_OVERLAP_R5

/-! The finite physical MP slit corrections glue to a single
genuine smooth time scalar on the old Cartesian exterior,
unchanged at infinity and exactly the original signed affine
clock on the finite section near every original root. -/
namespace EMClassification.MPCenters
open Set Filter Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {k:ℕ}

def OriginalMPFiniteCutData.nativeClock (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (D:OriginalMPFiniteCutData P B) (x:P.actualMPExteriorOpen) : ℝ :=
  axisRead 0 x.val+∑i:Fin k,D.W P B i (P.mpActualOriginalExteriorRadius i x)

theorem OriginalMPFiniteCutData.nativeClock_smooth
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B) :
    ContMDiff STModel RModel ∞ (D.nativeClock P B) := by
  let X:=P.actualMPExteriorOpen
  let r:=P.mpActualOriginalExteriorRadius
  let y:=fun x:X=>normMPNativeSpatialProjection x.val
  let I:=modelWithCornersSelf ℝ Spatial
  have yC : ContMDiff STModel I ∞ y :=
    normMPNativeSpatialProjection.contDiff.contMDiff.comp (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=X))
  have tC : ContMDiff STModel RModel ∞ (fun x:X=>axisRead 0 x.val) :=
    (axisRead 0).contDiff.contMDiff.comp (contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=X))
  have A (i:Fin k) : ContMDiff STModel RModel ∞ (fun x:X=>D.W P B i (r i x)) := by
    intro x
    have H:=norm_MP_actual_ambient_radius_smooth_away (P.center i) (y x)
      (P.actual_mp_exterior_in_original_spatial_model x i)
    have rc : ContMDiffAt STModel RModel ∞ (r i) x := H.1.contMDiffAt.comp x yC.contMDiffAt
    have rp : 0<r i x:=H.2
    have F := ((D.clock_receipts P B i 0).1 (r i x) rp).contDiffAt (Ioi_mem_nhds rp)
    exact F.contMDiffAt.comp x rc
  exact tC.add (ContMDiff.sum (fun i _=>A i))

theorem OriginalMPFiniteCutData.nativeClock_off_all_supports
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (x:P.actualMPExteriorOpen) (H:∀i,2*D.cutWidth i≤P.mpActualOriginalExteriorRadius i x) :
    D.nativeClock P B x=axisRead 0 x.val := by
  unfold OriginalMPFiniteCutData.nativeClock
  have Z (i:Fin k) : D.W P B i (P.mpActualOriginalExteriorRadius i x)=0 :=
    (D.clock_receipts P B i 0).2.2.1 _ (H i)
  simp only [Z,Finset.sum_const_zero,add_zero]

theorem OriginalMPFiniteCutData.nativeClock_reads_same_cut_at_one_native_site
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (x:P.actualMPExteriorOpen) (i:Fin k) (H:P.mpActualOriginalExteriorRadius i x<B.width i) :
    D.nativeClock P B x=axisRead 0 x.val+D.W P B i (P.mpActualOriginalExteriorRadius i x) := by
  classical
  unfold OriginalMPFiniteCutData.nativeClock
  have Z (j:Fin k) (J:j≠i) : D.W P B j (P.mpActualOriginalExteriorRadius j x)=0 := by
    have ne := P.mp_actual_original_attachment_open_targets_pairwise_disjoint
      B.maxWidth B.center_sep B.width B.width_le i j (Ne.symm J)
    have C : B.width j≤P.mpActualOriginalExteriorRadius j x := by
      by_contra! N
      exact Set.disjoint_left.mp ne H N
    exact (D.clock_receipts P B j 0).2.2.1 _ ((D.support_inside j).le.trans C)
  rw [Finset.sum_eq_single i (fun j _ J=>Z j J) (fun K=>(K (Finset.mem_univ i)).elim)]

theorem OriginalMPFiniteCutData.exact_ingressing_cut_affine_equation
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (i:Fin k) (τ₀:ℝ) :
    ∃c:ℝ,∀x:MPActualSignedCollar (B.width i), 0<x.2.1.val→x.2.1.val<D.cutWidth i→
      D.nativeClock P B ((B.transitions P i) x)=τ₀→x.1=c+D.cutC i*x.2.1.val := by
  obtain ⟨c,C⟩:=(D.clock_receipts P B i τ₀).2.2.2
  refine ⟨c,fun x rp rW X=>?_⟩
  let e:=B.transitions P i
  have R := P.mp_actual_signed_exterior_transition_reads_same_physical_radius i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x rp
  have RR : P.mpActualOriginalExteriorRadius i (e x)=x.2.1.val:=R
  have H:P.mpActualOriginalExteriorRadius i (e x)<B.width i:=RR.symm ▸ x.2.1.property.2
  change D.nativeClock P B (e x)=τ₀ at X
  rw [D.nativeClock_reads_same_cut_at_one_native_site P B (e x) i H,RR] at X
  have F:=P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x rp
  have S : axisRead 0 (e x).val=x.1-mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) x.2.1.val := by
    change (e x).val=_ at F
    rw [F,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).1,one_mul]
  have eq := C x.2.1.val ⟨rp,rW⟩ (axisRead 0 (e x).val) X
  rw [S,sub_add_cancel] at eq
  exact eq

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeClock_smooth
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeClock_off_all_supports
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeClock_reads_same_cut_at_one_native_site
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.exact_ingressing_cut_affine_equation
