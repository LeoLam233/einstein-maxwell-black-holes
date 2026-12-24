import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_WIDTHS_AND_CAUSAL_PRICES_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_CUTOFF_CUT_CLOCK_R4
import TOD2_REALIZATION_MP_ACTUAL_TRUE_TEMPORAL_RADIAL_CUTOFF_CAP_R4

/-! Choose cut corrections for the same actual family of physical
signed attachments. Their real support stays well inside each
original collar, and the physical temporal inequality is supplied
by the same true puncture fields. -/
namespace EMClassification.MPCenters
open Set Filter Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {k:ℕ}

structure OriginalMPFiniteCutData (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) where
  cutWidth:Fin k→ℝ
  cutC:Fin k→ℝ
  width_pos:∀i,0<cutWidth i
  support_inside:∀i,2*cutWidth i<B.width i
  c_pos:∀i,0<cutC i
  matter_cap : ∀ (i : Fin k) (r : ℝ) (n : KNUnitDirection), r ∈ Ioo (0 : ℝ) (2 * cutWidth i) →
    ∀ (sep:∀j,P.actualMPBlowupPosition i r n.val≠P.center j),
    0<(P.mass i/r+P.actualMPRegularBase i)^2-cutC i∧
    (P.mass i/r+P.actualMPRegularBase i)^2-cutC i<
      (P.H ⟨P.actualMPBlowupPosition i r n.val,sep⟩)^2

theorem mp_actual_original_ingress_family_admits_same_disjoint_cut_data
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) : Nonempty (OriginalMPFiniteCutData P B) := by
  classical
  choose C C0 δ δ0 Q using fun i=>P.mp_actual_original_radial_cutoff_derivative_has_uniform_physical_temporal_cap i
  let w:=fun i:Fin k=>min (B.width i/4) (δ i/4)
  have w0 (i:Fin k):0<w i:=lt_min (div_pos (B.width_pos i) (by norm_num)) (div_pos (δ0 i) (by norm_num))
  refine ⟨⟨w,C,w0,?_,C0,?_⟩⟩
  · intro i
    have H:w i≤B.width i/4:=min_le_left _ _
    linarith only [H,B.width_pos i]
  · intro i r n R A
    have H:w i≤δ i/4:=min_le_right _ _
    exact Q i r n R.1 (by linarith only [R.2,H,δ0 i]) A

def OriginalMPFiniteCutData.W (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (D:OriginalMPFiniteCutData P B) (i:Fin k) : ℝ→ℝ :=
  P.mpActualOriginalCutTimeCorrection i (D.cutC i) (D.cutWidth i) (D.width_pos i)

def OriginalMPFiniteCutData.χ (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (D:OriginalMPFiniteCutData P B) (i:Fin k) : ℝ→ℝ :=
  mpActualOriginalCutRadialBump (D.cutWidth i) (D.width_pos i)

theorem OriginalMPFiniteCutData.clock_receipts (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (D:OriginalMPFiniteCutData P B) (i:Fin k) (τ₀:ℝ) :
    ContDiffOn ℝ ∞ (D.W P B i) (Ioi (0:ℝ))∧
    (∀r>0,HasDerivAt (D.W P B i) ((D.χ P B i r)*((P.mass i/r+P.actualMPRegularBase i)^2-D.cutC i)) r)∧
    (∀r≥2*D.cutWidth i,D.W P B i r=0)∧
    ∃c:ℝ,∀r∈Ioo (0:ℝ) (D.cutWidth i),∀τ:ℝ,τ+D.W P B i r=τ₀→
      τ+mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) r=c+D.cutC i*r :=
  P.mp_actual_original_cut_clock_compact_transition_and_exact_finite_root i
    (D.cutC i) (D.cutWidth i) τ₀ (D.width_pos i)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_ingress_family_admits_same_disjoint_cut_data
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.clock_receipts
