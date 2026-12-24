import TOD4_S1_ACTUAL_VERTICAL_ORBIT_COMPACT_NONRETURN_R2
import Mathlib.Topology.Constructions

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Fixed short auxiliary flow times define a genuine equivalence
relation near the compact achronal original cut. When two short
times compose, the same compact nonreturn lemma rules out the
intermediate possibility that their sum is too large. -/
def actualS1ShortVerticalSetoid
    {M : Type*} (U : Set M) (Φ : ℝ×M→M) (ρ : ℝ) (ρ0 : 0<ρ)
    (zero : ∀ p,Φ (0,p)=p)
    (undo : ∀ t p,Φ (-t,Φ (t,p))=p)
    (compose : ∀ t s p,Φ (s,Φ (t,p))=Φ (t+s,p))
    (short : ∀ a∈U,∀ b∈U,∀ t∈Icc (-(2*ρ)) (2*ρ),Φ (t,a)=b→|t|<ρ) :
    Setoid U where
  r a b := ∃ t∈Icc (-ρ) ρ,Φ (t,a.val)=b.val
  iseqv := by
    constructor
    · intro a
      exact ⟨0,⟨neg_nonpos.mpr ρ0.le,ρ0.le⟩,zero a.val⟩
    · rintro a b ⟨t,T,E⟩
      have R : -t∈Icc (-ρ) ρ := ⟨by linarith only [T.2],by linarith only [T.1]⟩
      exact ⟨-t,R,by rw [←E,undo]⟩
    · rintro a b c ⟨t,T,E⟩ ⟨s,S,F⟩
      have W : (t+s)∈Icc (-(2*ρ)) (2*ρ) :=
        ⟨by linarith only [T.1,S.1],by linarith only [T.2,S.2]⟩
      have J : Φ (t+s,a.val)=c.val := by rw [←compose,E,F]
      have U' := abs_lt.mp (short a.val a.property c.val c.property (t+s) W J)
      exact ⟨t+s,⟨U'.1.le,U'.2.le⟩,J⟩

theorem actualS1_short_vertical_setoid_projection_has_same_closed_relation
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (U : Set M) (Φ : ℝ×M→M) (C : Continuous Φ)
    (ρ : ℝ) (ρ0 : 0<ρ)
    (zero : ∀ p,Φ (0,p)=p)
    (undo : ∀ t p,Φ (-t,Φ (t,p))=p)
    (compose : ∀ t s p,Φ (s,Φ (t,p))=Φ (t+s,p))
    (short : ∀ a∈U,∀ b∈U,∀ t∈Icc (-(2*ρ)) (2*ρ),Φ (t,a)=b→|t|<ρ) :
    let S := actualS1ShortVerticalSetoid U Φ ρ ρ0 zero undo compose short
    let p : U→Quotient S := Quotient.mk S
    IsQuotientMap p ∧ IsClosed {q : U×U | p q.1=p q.2} := by
  dsimp only
  let S := actualS1ShortVerticalSetoid U Φ ρ ρ0 zero undo compose short
  let p : U→Quotient S := Quotient.mk S
  have qP : IsQuotientMap p := @isQuotientMap_quotient_mk' U _ S
  let R := actualS1VerticalFiniteRelation Φ (Icc (-ρ) ρ)
  have RC : IsClosed R := actualS1_same_bounded_vertical_orbit_relation_is_closed
    Φ C _ isCompact_Icc
  let f : U×U→M×M := fun q=>(q.1.val,q.2.val)
  have FC : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have E : {q : U×U | p q.1=p q.2}=f⁻¹' R := by
    ext q
    change p q.1=p q.2 ↔ ∃ t∈Icc (-ρ) ρ,Φ (t,q.1.val)=q.2.val
    constructor
    · exact fun H=>Quotient.exact H
    · exact fun H=>Quotient.sound H
  exact ⟨qP,E.symm ▸ RC.preimage FC⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1ShortVerticalSetoid
#print axioms EMClassification.Tod4.actualS1_short_vertical_setoid_projection_has_same_closed_relation