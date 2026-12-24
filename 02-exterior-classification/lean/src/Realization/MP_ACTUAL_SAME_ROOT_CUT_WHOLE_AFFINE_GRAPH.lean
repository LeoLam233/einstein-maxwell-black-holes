import TOD2_REALIZATION_MP_ACTUAL_FINITE_CUT_NATIVE_CLOCK_FORMULA_R3

/-! The original finite MP cut exactly fills the chosen local
affine signed radial graph; both implications are physical,
not merely the slope of a class of candidate points. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace ConverseGlue KNConverse
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {k:ℕ}

theorem OriginalMPFiniteCutData.exact_ingressing_cut_is_whole_affine_graph
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (i:Fin k) (τ₀:ℝ) :
    ∃c:ℝ,∀x:MPActualSignedCollar (B.width i),0<x.2.1.val→x.2.1.val<D.cutWidth i→
      (D.nativeClock P B ((B.transitions P i) x)=τ₀↔x.1=c+D.cutC i*x.2.1.val) := by
  obtain ⟨c,C⟩:=(D.clock_receipts P B i τ₀).2.2.2
  refine ⟨c,fun x rp rW=>?_⟩
  let e:=B.transitions P i
  let r:=x.2.1.val
  let s:=mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) r
  let W:=D.W P B i r
  have R := P.mp_actual_signed_exterior_transition_reads_same_physical_radius i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x rp
  have RR : P.mpActualOriginalExteriorRadius i (e x)=r := R
  have H:P.mpActualOriginalExteriorRadius i (e x)<B.width i := RR.symm ▸ x.2.1.property.2
  have F:=P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x rp
  have S : axisRead 0 (e x).val=x.1-s := by
    change (e x).val=_ at F
    rw [F,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).1,one_mul]
  have read : D.nativeClock P B (e x)=x.1-s+W := by
    rw [D.nativeClock_reads_same_cut_at_one_native_site P B (e x) i H,RR,S]
  have E:τ₀-W+s=c+D.cutC i*r := C r ⟨rp,rW⟩ (τ₀-W) (sub_add_cancel τ₀ W)
  change D.nativeClock P B (e x)=τ₀↔x.1=c+D.cutC i*r
  rw [read]
  constructor <;> intro Q <;> linarith only [E,Q]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.exact_ingressing_cut_is_whole_affine_graph
