import TOD2_REALIZATION_MP_ACTUAL_CUT_AMBIENT_CLOSURE_TRUE_CLOSED_RADIAL_GRAPH_R3
import TOD2_REALIZATION_KN_ACTUAL_CUT_AMBIENT_CLOSURE_TRUE_INGRESS_GRAPH_R4

/-! The original tied exterior has a genuinely nonempty horizon.
A physical root point on the actual cut lies in the closure of that
same open exterior and is a new, nonidentified collar point. -/
namespace EMClassification
open Set Filter Function Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem MPCenters.OriginalMPFiniteCutData.same_native_original_exterior_has_nonempty_frontier
    {k:ℕ} (P:MPCenters k) (B:MPCenters.OriginalMPFiniteIngoingData P)
    (C:MPCenters.OriginalMPFiniteCutData P B) (i:Fin k) :
    (frontier (range (exteriorIncl (B.transitions P)))).Nonempty := by
  let e:=B.transitions P
  obtain ⟨c,C₀⟩:=C.nativeAmbientClosure_is_same_closed_signed_graphed_cut P B i 0
  let x:MPActualSignedCollar (B.width i):=
    (c,⟨0,neg_neg_of_pos (B.width_pos i),B.width_pos i⟩,B.polarAnchor)
  let D:=range (exteriorIncl e)
  let q:=collarIncl e i x
  let S:=exteriorIncl e '' {y:P.actualMPExteriorOpen | C.nativeClock P B y=0}
  have E : q∈closure S:=
    (C₀ x (C.width_pos i)).mpr ⟨le_rfl,by change c=c+C.cutC i*0;rw [mul_zero,add_zero]⟩
  have N : q∉D := by
    have Z : x∉(e i).source:=by
      change ¬(0:ℝ)<0
      exact lt_irrefl _
    rw [show q=Sum.inr ⟨i,⟨x,Z⟩⟩ from collarIncl_beyond e i x Z]
    rintro ⟨y,Y⟩
    cases Y
  refine ⟨q,?_⟩
  change q∈closure D \ interior D
  exact ⟨closure_mono (image_subset_range _ _) E,fun H=>N (interior_subset H)⟩

theorem kn_actual_original_ingoing_same_exterior_has_nonempty_frontier
    (P:Parameters) (lo hi ρ:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (hρ:0<ρ) (Hhi:hi≤outer P+ρ) (n:KNUnitDirection) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    (frontier (range (exteriorIncl e))).Nonempty := by
  intro e
  obtain ⟨c,C₀⟩:=kn_actual_original_cut_ambient_closure_is_same_closed_ingress_graph P lo hi ρ 0 hl hh hρ Hhi
  let x:KNSignedCollarCarrier lo hi:=(c,⟨outer P,hl,hh⟩,n)
  let D:=range (exteriorIncl e)
  let q:=collarIncl e () x
  let S:=exteriorIncl e '' {y:KNExteriorCarrier P | knActualOriginalExteriorCutClock P ρ hρ y=0}
  have E : q∈closure S:=
    (C₀ x).mpr ⟨le_rfl,by change c=(0:ℝ)+c+(outer P-outer P);rw [zero_add,sub_self,add_zero]⟩
  have N : q∉D := by
    have Z : x∉(e ()).source:=by
      change ¬outer P<outer P
      exact lt_irrefl _
    rw [show q=Sum.inr ⟨(),⟨x,Z⟩⟩ from collarIncl_beyond e () x Z]
    rintro ⟨y,Y⟩
    cases Y
  refine ⟨q,?_⟩
  change q∈closure D \ interior D
  exact ⟨closure_mono (image_subset_range _ _) E,fun H=>N (interior_subset H)⟩

end
end EMClassification
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.same_native_original_exterior_has_nonempty_frontier
#print axioms EMClassification.kn_actual_original_ingoing_same_exterior_has_nonempty_frontier
