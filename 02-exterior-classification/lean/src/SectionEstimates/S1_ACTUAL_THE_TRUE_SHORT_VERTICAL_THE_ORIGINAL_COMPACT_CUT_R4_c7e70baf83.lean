import TOD4_TOD5_S1_ACTUAL_TRUE_SHORT_RESTARTS_GIVE_FIXED_CLOCK_INVERSES_ON_THE_SAME_OPEN_SOURCE_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_COPIED_VERTICAL_TIMELIKE_PROJECTIONS_EXCLUDE_LONG_RETURNS_TO_THE_SAME_COMPACT_CUT
import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_NO_GLOBAL_FLOW
import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATION_LOCAL_READBACK_PRICE_R3

open Set Function Topology
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The original compact labelled cut embeds as a compact subset
of the actual open Hausdorff short-vertical base. A representative
is moved by the one genuine signed vertical motion. No argument
uses global completeness of that motion or injectivity of its
projection into the original ambient space. -/
theorem actualS1_true_signed_vertical_and_original_achronal_cut_produce_their_actual_short_base
    {X M : Type*} [TopologicalSpace X] [T2Space X]
    (K W : Set X) (Kc : IsCompact K) (Wo : IsOpen W) (KW : K⊆W)
    (π : X→M) (Chron : M→M→Prop)
    (achronal : ∀ a∈K,∀ b∈K,¬Chron (π a) (π b))
    (R r : ℝ) (r0 : 0<r) (rR : 3*r≤R)
    (Φ : X×ℝ→X) (C : ContinuousOn Φ (W×ˢIcc (-R) R))
    (zero : ∀ x∈W,Φ (x,0)=x) (native : ActualS1RestartVerticalGerm W R Φ)
    (past : ∀ x∈W,∀ t∈Icc (-R) R,t<0→Chron (π (Φ (x,t))) (π x))
    (future : ∀ x∈W,∀ t∈Icc (-R) R,0<t→Chron (π x) (π (Φ (x,t)))) :
    let f := fun p : ℝ×X=>Φ (p.2,p.1)
    ∃ (U : Set X) (_Uo : IsOpen U) (KU : K⊆U) (_UW : U⊆W)
      (A : ActualS1ShortLocalFlowData U f r),
      let S := actualS1ShortLocalFlowSetoid U f r A
      let p : U→Quotient S := Quotient.mk S
      IsOpenQuotientMap p ∧ T2Space (Quotient S) ∧
      Topology.IsClosedEmbedding (fun x : K=>p ⟨x.val,KU x.property⟩) := by
  intro f
  let F : Icc (-R) R×W→X := fun z=>Φ (z.2.val,z.1.val)
  have FC : Continuous F := by
    apply C.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
    intro z
    exact ⟨z.2.property,z.1.property⟩
  obtain ⟨U,Uo,KU,UW,N⟩ := actualS1_same_short_copied_vertical_has_no_long_returns_near_its_original_achronal_projection
    π Chron K W Kc Wo KW achronal r R r0 F FC
    (fun t a=>past a.val a.property t.val t.property) (fun t a=>future a.val a.property t.val t.property)
  have inc : Icc (-(2*r)) (2*r)⊆Icc (-R) R := by
    intro t T
    exact ⟨by linarith only [rR,r0,T.1],by linarith only [rR,r0,T.2]⟩
  have inc' : Icc (-r) r⊆Icc (-R) R := by
    intro t T
    exact ⟨by linarith only [rR,r0,T.1],by linarith only [rR,r0,T.2]⟩
  let lift (z : Icc (-r) r×U) : Icc (-R) R×W :=
    (⟨z.1.val,inc' z.1.property⟩,⟨z.2.val,UW z.2.property⟩)
  have liftC : Continuous lift :=
    (((continuous_subtype_val.comp continuous_fst).subtype_mk (fun z : Icc (-r) r×U=>inc' z.1.property))).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk (fun z : Icc (-r) r×U=>UW z.2.property))
  let A : ActualS1ShortLocalFlowData U f r :=
    { positive := r0
      zero := fun x X=>zero x (UW X)
      reverse := fun x X y Y t T H=>
        actualS1_original_pasted_signed_vertical_reverses_in_same_source W R r r0 rR Φ C zero native
          x (UW X) y (UW Y) t T H
      compose := fun x X y Y z _ t T s S H J=>
        (actualS1_original_pasted_signed_vertical_has_restarts_on_its_real_short_clock W R r r0 rR
          Φ C zero native x (UW X) y (UW Y) t T H s S).trans J
      nonreturn := fun x X y Y t T H=>N ⟨t,inc T⟩ ⟨x,UW X⟩ ⟨y,UW Y⟩ X Y H
      joint := FC.comp liftC }
  have move (t : ℝ) (T : t∈Icc (-r) r) (a : X) (B : a∈U) (E : f (t,a)∈U) :
      ∃ e : OpenPartialHomeomorph X X,a∈e.source∧EqOn e (fun x=>f (t,x)) e.source := by
    obtain ⟨e,src,_,rep,_⟩ := actualS1_true_signed_restart_has_fixed_time_open_partial_moves
      W Wo R r r0 rR Φ C zero native t T
    have X' : a∈W∩(fun x=>Φ (x,t)) ⁻¹' W := ⟨UW B,UW E⟩
    exact ⟨e,src.symm ▸ X',fun x _=>rep x⟩
  obtain ⟨O,T⟩ := actualS1_original_short_local_flow_has_open_Hausdorff_quotient U Uo f r A move
  let S := actualS1ShortLocalFlowSetoid U f r A
  let p : U→Quotient S := Quotient.mk S
  let j : K→Quotient S := fun x=>p ⟨x.val,KU x.property⟩
  let _ : T2Space (Quotient S) := T
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have jc : Continuous j := O.continuous.comp (continuous_subtype_val.subtype_mk (fun x : K=>KU x.property))
  have ji : Injective j := by
    intro a b E
    obtain ⟨t,T,P⟩ : ∃ t∈Icc (-r) r,Φ (a.val,t)=b.val := Quotient.exact E
    rcases lt_trichotomy t 0 with H|H|H
    · exact False.elim (achronal b.val b.property a.val a.property (P ▸ past a.val (KW a.property) t (inc' T) H))
    · subst t
      exact Subtype.ext ((zero a.val (KW a.property)).symm.trans P)
    · exact False.elim (achronal a.val a.property b.val b.property (P ▸ future a.val (KW a.property) t (inc' T) H))
  exact ⟨U,Uo,KU,UW,A,O,T,jc.isClosedEmbedding ji⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_signed_vertical_and_original_achronal_cut_produce_their_actual_short_base

