import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_CLOCK_AND_WHOLE_AFFINE_TRACE_R3
import TOD2_REALIZATION_ACTUAL_OFFSET_AFFINE_GRAPH_CLOSURE_R2

/-! The literal ambient closure of the original KN cut sees the
full sphere of its physical root, with one exact closed affine side. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem kn_actual_original_cut_ambient_closure_is_same_closed_ingress_graph
    (P:Parameters) (lo hi ρ τ:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (hρ:0<ρ) (hhi:hi≤outer P+ρ) :
    let X:=KNExteriorCarrier P
    let K:=KNSignedCollarCarrier lo hi
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let S:=exteriorIncl e '' {y:X|knActualOriginalExteriorCutClock P ρ hρ y=τ}
    ∃c:ℝ,∀x:K,
      collarIncl e () x∈closure S↔outer P≤x.2.1.val∧x.1=τ+c+(x.2.1.val-outer P) := by
  intro X K e S
  obtain ⟨c,C⟩:=kn_actual_original_exterior_cut_clock_matches_whole_ingress P lo hi ρ hl hh hρ hhi
  let f:=collarIncl e ()
  let g:=knActualOriginalExteriorCutClock P ρ hρ
  let V:Set K:={x|outer P<x.2.1.val∧x.1=(τ+c)+1*(x.2.1.val-outer P)}
  have E : f ⁻¹' S=V := by
    change collarIncl e () ⁻¹' (exteriorIncl e '' {y:X|g y=τ})=V
    rw [collar_preimage_exterior]
    ext x
    change (outer P<x.2.1.val∧g ((e ()) x)=τ)↔
      (outer P<x.2.1.val∧x.1=(τ+c)+1*(x.2.1.val-outer P))
    constructor
    · rintro ⟨X,T⟩
      refine ⟨X,?_⟩
      have U:=C x X
      change g ((e ()) x)=x.1-c-(x.2.1.val-outer P) at U
      linarith only [T,U]
    · rintro ⟨X,T⟩
      refine ⟨X,?_⟩
      have U:=C x X
      change g ((e ()) x)=x.1-c-(x.2.1.val-outer P) at U
      linarith only [T,U]
  have h:=original_collar_openEmbedding e ()
  have A : f ⁻¹' closure S=closure V:=by
    rw [h.isOpenMap.preimage_closure_eq_closure_preimage h.continuous,E]
  have B : closure V={x:K|outer P≤x.2.1.val∧x.1=(τ+c)+1*(x.2.1.val-outer P)}:=
    original_offset_affine_graph_closure_is_the_same_closed_side (S:=KNUnitDirection)
      lo hi (outer P) (τ+c) 1
  refine ⟨c,fun x=>?_⟩
  change x∈f ⁻¹' closure S↔_
  rw [A,B]
  simp only [mem_ofPred_eq,one_mul]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_cut_ambient_closure_is_same_closed_ingress_graph
