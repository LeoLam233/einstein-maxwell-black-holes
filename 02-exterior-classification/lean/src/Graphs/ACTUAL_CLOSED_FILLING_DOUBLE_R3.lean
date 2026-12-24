import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Bases

/-! The closed filling from two actual copies of the same truncation.
The first coordinate is the signed value of a genuine boundary
defining function. Its image in ℝ × B is a model of the exact
identity double, with no identification of distinct end points. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section

variable {B : Type*} [TopologicalSpace B]

def actualFillingDoubleCopies (d : B→ℝ) (s : Bool) (x : B) : ℝ×B :=
  (if s then d x else -d x,x)

def ActualFillingDouble (d : B→ℝ) :=
  {x : ℝ×B // x∈range (fun y : Bool×B=>actualFillingDoubleCopies d y.1 y.2)}

instance (d : B→ℝ) : TopologicalSpace (ActualFillingDouble d) :=
  inferInstanceAs (TopologicalSpace {x : ℝ×B // x∈range (fun y : Bool×B=>actualFillingDoubleCopies d y.1 y.2)})

instance (d : B→ℝ) [T2Space B] : T2Space (ActualFillingDouble d) :=
  inferInstanceAs (T2Space {x : ℝ×B // x∈range (fun y : Bool×B=>actualFillingDoubleCopies d y.1 y.2)})

instance (d : B→ℝ) [SecondCountableTopology B] :
    SecondCountableTopology (ActualFillingDouble d) :=
  inferInstanceAs (SecondCountableTopology {x : ℝ×B //
    x∈range (fun y : Bool×B=>actualFillingDoubleCopies d y.1 y.2)})

def actualFillingDoubleIncl (d : B→ℝ) (s : Bool) (x : B) : ActualFillingDouble d :=
  ⟨actualFillingDoubleCopies d s x,⟨(s,x),rfl⟩⟩

omit [TopologicalSpace B] in theorem actualFillingDouble_incl_eq_iff
    (d : B→ℝ) (s t : Bool) (x y : B) :
    actualFillingDoubleIncl d s x=actualFillingDoubleIncl d t y ↔ x=y ∧ (s=t∨d x=0) := by
  constructor
  · intro E
    have ey := congrArg (fun z : ActualFillingDouble d=>z.val.2) E
    change x=y at ey
    refine ⟨ey,?_⟩
    subst y
    by_cases h : s=t
    · exact Or.inl h
    · right
      have e := congrArg (fun z : ActualFillingDouble d=>z.val.1) E
      change (if s then d x else -d x)=(if t then d x else -d x) at e
      cases s <;> cases t
      · exact (h rfl).elim
      · simp only [Bool.false_eq_true,ite_false,ite_true] at e
        linarith only [e]
      · simp only [Bool.false_eq_true,ite_false,ite_true] at e
        linarith only [e]
      · exact (h rfl).elim
  · rintro ⟨rfl,eq⟩
    apply Subtype.ext
    apply Prod.ext
    · change (if s then d x else -d x)=(if t then d x else -d x)
      rcases eq with rfl|zero
      · rfl
      · simp only [zero,neg_zero,ite_self]
    · rfl

theorem actualFillingDouble_incl_continuous (d : B→ℝ) (D : Continuous d) (s : Bool) :
    Continuous (actualFillingDoubleIncl d s) := by
  apply Continuous.subtype_mk
  change Continuous (fun x=>(if s then d x else -d x,x))
  cases s
  · exact D.neg.prodMk continuous_id
  · exact D.prodMk continuous_id

omit [TopologicalSpace B] in theorem actualFillingDouble_incls_cover (d : B→ℝ) :
    range (actualFillingDoubleIncl d false)∪range (actualFillingDoubleIncl d true)=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨⟨s,x⟩,e⟩ := z.property
  have zE : actualFillingDoubleIncl d s x=z := Subtype.ext e
  cases s
  · exact Or.inl ⟨x,zE⟩
  · exact Or.inr ⟨x,zE⟩

theorem actualFillingDouble_compact [CompactSpace B] (d : B→ℝ) (D : Continuous d) :
    CompactSpace (ActualFillingDouble d) := by
  constructor
  rw [←actualFillingDouble_incls_cover d]
  exact (isCompact_range (actualFillingDouble_incl_continuous d D false)).union
    (isCompact_range (actualFillingDouble_incl_continuous d D true))

theorem actualFillingDouble_connected [ConnectedSpace B] (d : B→ℝ) (D : Continuous d)
    (S : {x | d x=0}.Nonempty) :
    ConnectedSpace (ActualFillingDouble d) := by
  obtain ⟨x,hx⟩ := S
  let c₀ := actualFillingDoubleIncl d false
  let c₁ := actualFillingDoubleIncl d true
  have E : c₀ x=c₁ x := (actualFillingDouble_incl_eq_iff d false true x x).mpr ⟨rfl,Or.inr hx⟩
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := ⟨c₀ x⟩ }
  rw [←actualFillingDouble_incls_cover d]
  exact IsPreconnected.union' ⟨c₀ x,⟨x,rfl⟩,⟨x,E.symm⟩⟩
    (isPreconnected_range (actualFillingDouble_incl_continuous d D false))
    (isPreconnected_range (actualFillingDouble_incl_continuous d D true))

def actualFillingDoubleReflect (d : B→ℝ) (z : ActualFillingDouble d) : ActualFillingDouble d := by
  refine ⟨(-z.val.1,z.val.2),?_⟩
  obtain ⟨⟨s,x⟩,h⟩ := z.property
  refine ⟨(!s,x),?_⟩
  rw [←h]
  cases s <;> simp [actualFillingDoubleCopies]

omit [TopologicalSpace B] in theorem actualFillingDouble_reflection_reads_same_incl
    (d : B→ℝ) (s : Bool) (x : B) :
    actualFillingDoubleReflect d (actualFillingDoubleIncl d s x)=actualFillingDoubleIncl d (!s) x := by
  apply Subtype.ext
  cases s <;> simp [actualFillingDoubleReflect,actualFillingDoubleIncl,actualFillingDoubleCopies]

theorem actualFillingDouble_reflection_is_continuous_involution (d : B→ℝ) :
    Continuous (actualFillingDoubleReflect d) ∧ Involutive (actualFillingDoubleReflect d) := by
  constructor
  · apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).neg.prodMk
      (continuous_snd.comp continuous_subtype_val)
  · intro x
    apply Subtype.ext
    change (-(-x.val.1),x.val.2)=x.val
    rw [neg_neg]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingDouble_incl_eq_iff
#print axioms EMClassification.Tod4.actualFillingDouble_compact
#print axioms EMClassification.Tod4.actualFillingDouble_connected
#print axioms EMClassification.Tod4.actualFillingDouble_reflection_is_continuous_involution
