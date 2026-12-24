import C30RSeatSpin.OriginalPhysicalAllActualFiniteRoomsMakeOneOriginalAttachedSignedCrossingAtlasR2
import C30RSeatSpin.OriginalPhysicalTheSameOrbitEndCutsFillOnlyTheTrueCompactFacesAndKeepAllOriginalUnboundedCollarsR3

/-! The compact part is the original compact cutoff, with its own true
finite caps attached. The logarithmic ends that remain unbounded are
not made into seams. Its positive quotient reader is that of the
already chosen finite attachment. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology TopologicalSpace SpinEnd Tod4 EMClassification.Tod3.C30RSeatFlux
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uY
variable {Q I J:Type*}[TopologicalSpace Q][Fintype I][Fintype J]
  (Y:I→Type uY)(Z:J→Type uY)[∀i,TopologicalSpace (Y i)][∀j,TopologicalSpace (Z j)]

abbrev c30rTod2ActualRemainingAndAttachedAngles (k:I⊕J):Type _ :=
  Sum.elim Y Z k
instance (k:I⊕J):TopologicalSpace (c30rTod2ActualRemainingAndAttachedAngles Y Z k):=by
  cases k with
  | inl i => exact inferInstanceAs (TopologicalSpace (Y i))
  | inr j => exact inferInstanceAs (TopologicalSpace (Z j))

def c30rTod2TheSameRegularAugmentedRimCollars
    (C:∀i,ActualTopologicalProductCollar Q (Y i))(W:∀j,ActualTopologicalProductCollar Q (Z j)):
    ∀k,ActualTopologicalProductCollar Q (c30rTod2ActualRemainingAndAttachedAngles Y Z k)
  | .inl i => C i
  | .inr j => W j

set_option maxRecDepth 11000 in
theorem c30rTod2_the_same_actual_finite_caps_compactify_the_original_exhaustion_without_changing_the_unbounded_collars
    [∀j,CompactSpace (Z j)]
    (C:∀i,ActualTopologicalProductCollar Q (Y i))(W:∀j,ActualTopologicalProductCollar Q (Z j))
    (sep:Pairwise fun i j=>Disjoint ((W i).U:Set Q) ((W j).U:Set Q))
    (ang:∀j,Z j≃ₜActualEndUnitSphere)(a:J→ℝ)(ap:∀j,0<a j)
    (small:∀j,2*a j<Real.exp (-(W j).lower)):
    let U:=fun j=>(W j).U
    let L:=fun j=>Real.exp (-(W j).lower)
    let charts:=fun j=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (W j)
    let D:=theSameActualRegularFiniteFaceAttachment U L charts sep
    let V:=fun j=>range (D.collar j)
    let room (j:J):V j≃ₜZ j×Ico (0:ℝ) (L j):=(D.collar_openEmbedding j).isEmbedding.toHomeomorph.symm
    let outer (j:J):V j≃ₜActualEndUnitSphere×Ico (0:ℝ) (L j):=(room j).trans ((ang j).prodCongr (Homeomorph.refl _))
    let b:=actualSpinOriginalFiniteCompactBoundaryHeight V L a outer
    let X:=ActualSpinCompactHeightDouble b
    let r:=actualSpinSignedCompactHeightDouble b
    let Pos:Set X:={x|0<r x}
    let all:=c30rTod2TheSameRegularAugmentedRimCollars (Q:=Q) Y Z C W
    ∀(td:T2Space D.Space)(bc:Continuous b)(bn:∀x,0≤b x)(seamOld:∀x,b x=0↔x∉range D.old)
      (π:Pos≃ₜQ)(project:∀q,actualSpinProjectCompactHeightDouble b (π.symm q).val=D.old q)
      (d:I⊕J→ℝ),
      (∀j,(W j).lower<d (.inr j)) →
      Pairwise (fun i j=>Disjoint ((all i).U:Set Q) ((all j).U:Set Q)) →
      IsCompact (originalDistinctAngularEndCut all d (Finset.univ:Finset (I⊕J))) →
      let eh:=actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn
      let e₀:=eh.symm.trans π
      ∃(away:∀i q,q∈(C i).U→(1/2:ℝ)≤b (e₀.symm q).val),
        (eh.trans e₀)=π ∧
        let Cx:=fun i=>actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e₀ (C i)
          (1/2) (by norm_num) (away i)
        IsCompact (originalDistinctAngularEndCut Cx (fun i=>d (.inl i)) (Finset.univ:Finset I)):=by
  classical
  intro U L charts D V room outer b X r Pos all td bc bn seamOld π project d deep disj comp eh e₀
  letI : T2Space D.Space := td
  letI (j:J):CompactSpace (c30rTod2ActualRemainingAndAttachedAngles Y Z (Sum.inr j)) := inferInstanceAs (CompactSpace (Z j))
  have old(q:Q):(e₀.symm q).val=D.old q:=project q
  have apart(i:I)(q:Q)(hq:q∈(C i).U)(j:J):(e₀.symm q).val∉V j:=by
    rintro ⟨z,hz⟩
    have hit:D.collar j z=D.old q:=hz.trans (old q)
    obtain ⟨x,eq,_⟩:=(D.collar_eq_old j z q).mp hit
    have qW:q∈(W j).U:=eq ▸ x.property
    exact Set.disjoint_left.mp (disj (show Sum.inl i≠(Sum.inr j:I⊕J) from by intro e;cases e)) hq qW
  have away(i:I)(q:Q)(hq:q∈(C i).U):(1/2:ℝ)≤b (e₀.symm q).val:=by
    have constant(j:J):1-actualSpinOneOriginalCompactBoundaryHeight (V j) (L j) (a j) (outer j) (e₀.symm q).val=0:=by
      rw [((actual_spin_a_genuine_original_compact_boundary_collar_pays_its_nonnegative_global_height_and_its_exact_small_normal_clock
        (V j) (D.collar_openEmbedding j).isOpen_range (L j) (a j) (ap j) (small j) (outer j)).2.2.2.2
          (e₀.symm q).val (apart i q hq j)),sub_self]
    change (1/2:ℝ)≤1-Finset.univ.sum (fun j:J=>1-actualSpinOneOriginalCompactBoundaryHeight (V j) (L j) (a j) (outer j) (e₀.symm q).val)
    rw [Finset.sum_eq_zero (fun j _=>constant j),sub_zero]
    norm_num
  let rr(j:J):=Real.exp (-d (.inr j))
  have rl(j:J):rr j<L j:=Real.exp_lt_exp.mpr (neg_lt_neg (deep j))
  let lift (j:J)(z:Z j×Icc (0:ℝ) (rr j)):OriginalRegularFiniteWindow (Z j) (L j):=
    (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans_lt (rl j)⟩)
  let cap (j:J):C(Z j×Icc (0:ℝ) (rr j),D.Space):={
    toFun:=fun z=>D.collar j (lift j z)
    continuous_toFun:=(D.collar_openEmbedding j).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))}
  have edge:∀x,b x=0→∃j:J,∃ y:Z j,cap j (y,⟨0,le_rfl,(Real.exp_pos _).le⟩)=x:=by
    intro x hx
    have outside: x∉range D.old := (seamOld x).mp hx
    rcases D.whole_actual_carrier_is_covered x with hit|⟨j,z,hz⟩
    · exact (outside hit).elim
    · have hz₀:z∈D.face j:=by
        by_contra nz
        let p:↥((D.face j)ᶜ:Set (OriginalRegularFiniteWindow (Z j) (L j))):=⟨z,nz⟩
        exact outside ⟨((D.positive j).symm p).val,(D.collar_on_positive j p).symm.trans hz⟩
      refine ⟨j,z.1,?_⟩
      change D.collar j (lift j (z.1,⟨0,le_rfl,(Real.exp_pos _).le⟩))=x
      have e:lift j (z.1,⟨0,le_rfl,(Real.exp_pos _).le⟩)=z:=
        Prod.ext rfl (Subtype.ext (show (0:ℝ)=z.2.val from (show z.2.val=(0:ℝ) from hz₀).symm))
      rw [e]
      exact hz
  have read (j:J)(q:Q)(hq:q∈(W j).U):
      let y:=(W j).coordinates ⟨q,hq⟩
      ∀h:d (.inr j)<y.2.val,
        cap j (y.1,⟨Real.exp (-y.2.val),(Real.exp_pos _).le,
          Real.exp_le_exp.mpr (neg_le_neg h.le)⟩)=(e₀.symm q).val:=by
    intro y h
    rw [old q]
    let z:↥((D.face j)ᶜ:Set (OriginalRegularFiniteWindow (Z j) (L j))):=D.positive j ⟨q,hq⟩
    change D.collar j (lift j _) = D.old q
    have eq:lift j (y.1,⟨Real.exp (-y.2.val),(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg h.le)⟩)=z.val:=rfl
    rw [eq,D.collar_on_positive]
    exact congrArg D.old (congrArg Subtype.val ((D.positive j).symm_apply_apply ⟨q,hq⟩))
  refine ⟨away,?_,?_⟩
  · ext q
    change π (eh.symm (eh q))=π q
    rw [eh.symm_apply_apply]
  · exact (actual_spin_the_original_cut_with_its_own_finite_physical_caps_gives_the_same_filled_half_and_its_true_compact_remaining_cut
      bc bn e₀ all d disj comp (fun _=>(1/2:ℝ)) (fun _=>by norm_num) away cap edge read).2.2

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_the_same_actual_finite_caps_compactify_the_original_exhaustion_without_changing_the_unbounded_collars
