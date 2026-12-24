import TOD4_TOD5_S1_ACTUAL_THE_RECENTERED_LARGE_EXACT_RECTANGLE_READS_THE_SAME_SHORT_VISIBLE_QUOTIENT_WITHOUT_PRESCRIBED_ROOT_RANGES_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 2250000 in
/-- Move the very same local weak native height into the original
Hausdorff short quotient chart. Its continuous contact is a section
over precisely the same local closed visible base and never switches
the label: it is recovered using the original short return. -/
theorem actualS1_the_native_weak_contact_is_a_continuous_section_on_the_same_local_closed_visible_short_base
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (e : ℝ×Y→X) (a : ℝ) (C : Set Y) (s : C→ℝ) (sC : Continuous s)
    (S : ∀ y : C,s y-a∈Icc (-r) r)
    (base : ∀ y : Y,e (a,y)∈U) (contact : ∀ y : C,e (s y,y.val)∈U)
    (EC : ContinuousOn e {q | q.1∈Icc (a-r) (a+r)})
    (move : ∀ y : C,φ (s y-a,e (a,y.val))=e (s y,y.val)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    let β (y : Y) := p ⟨e (a,y),base y⟩
    ∀ (D : Set (Quotient R)),
      Topology.IsOpenEmbedding β →
      (∀ y, y∈C↔β y∈D) →
      ∃ g : Quotient R→U, ContinuousOn g (D∩range β) ∧
        (∀ y : C,g (β y.val)=⟨e (s y,y.val),contact y⟩) ∧
        ∀ q∈D∩range β,p (g q)=q := by
  classical
  intro R p β D BE read
  let j (y : C) : U := ⟨e (s y,y.val),contact y⟩
  have L : Continuous (fun y : C=>e (s y,y.val)) :=
    EC.comp_continuous (sC.prodMk continuous_subtype_val) (fun y=>by
      change s y∈Icc (a-r) (a+r)
      exact ⟨by linarith only [(S y).1],by linarith only [(S y).2]⟩)
  have jc : Continuous j := L.subtype_mk _
  have P (y : C) : p (j y)=β y.val := by
    symm
    exact Quotient.sound (show R.r ⟨e (a,y.val),base y.val⟩ (j y) from ⟨s y-a,S y,move y⟩)
  let I : Set (Quotient R) := D∩range β
  let f (y : C) : I := ⟨β y.val, (read y.val).mp y.property, mem_range_self y.val⟩
  have fs : Surjective f := by
    intro x
    obtain ⟨y,Y⟩ := x.property.2
    have yc : y∈C := (read y).mpr (Y.symm ▸ x.property.1)
    exact ⟨⟨y,yc⟩,Subtype.ext Y⟩
  have fE : IsEmbedding f := by
    have E₀ : IsEmbedding (Subtype.val : I→Quotient R) := IsEmbedding.subtypeVal
    apply E₀.of_comp_iff.mp
    change IsEmbedding (β∘(Subtype.val : C→Y))
    exact BE.isEmbedding.comp IsEmbedding.subtypeVal
  let H : C ≃ₜ I := fE.toHomeomorphOfSurjective fs
  have hv (y : C) : H y=f y := rfl
  let g (q : Quotient R) : U := if Q : q∈D∩range β then j (H.symm ⟨q,Q⟩) else Quotient.out q
  have GG (q : I) : g q.val=j (H.symm q) := dite_eq_left q.property
  have Gc : ContinuousOn g (D∩range β) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun q : I=>g q.val)
    rw [show (fun q : I=>g q.val) = j∘H.symm from funext GG]
    exact jc.comp H.symm.continuous
  refine ⟨g,Gc,?_,?_⟩
  · intro y
    have E : g (β y.val)=j (H.symm (H y)) := by
      rw [hv y]
      exact GG (f y)
    rwa [H.symm_apply_apply] at E
  · intro q Q
    let z : I := ⟨q,Q⟩
    rw [show g q=j (H.symm z) from GG z,P]
    have E := congrArg Subtype.val (H.apply_symm_apply z)
    exact E

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_native_weak_contact_is_a_continuous_section_on_the_same_local_closed_visible_short_base
