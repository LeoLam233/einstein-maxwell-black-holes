import TOD4_TOD5_S1_ACTUAL_THE_SAME_SHORT_CLASS_FORCES_THE_FULL_LABELLED_OVERLAP_OF_TWO_LARGER_ORIGINAL_TEMPORAL_PRODUCTS_R3

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology
noncomputable section

/-- The true short-flow class and the original real time together
separate points of the labelled source. This does not compare the
possibly coincident ambient spacetime projections. -/
theorem actualS1_true_short_class_and_clock_separate_the_labelled_source
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    Function.Injective (fun x : U=>(p x,τ x.val)) := by
  intro R p x y E
  have xy : p x=p y := congrArg Prod.fst E
  have txy : τ x.val=τ y.val := congrArg Prod.snd E
  have rel : R.r x y := Quotient.exact xy
  obtain ⟨t,T,M⟩ := rel
  have c := clk x.val x.property t T
  rw [M] at c
  have t0 : t=0 := by linarith only [c,txy]
  apply Subtype.ext
  rwa [t0,A.zero x.val x.property] at M

/-- An original old anchor whose projected class is a fixed-clock
representative is exactly the physical point returned by the same
receiving rectangle at the anchor's own true clock. Neither the
screen nor its roots need be recentered at the other chart. -/
theorem actualS1_a_true_receiving_short_rectangle_recovers_every_old_anchor_in_its_own_transverse_class
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (F : OpenPartialHomeomorph (ℝ×Y) X) (a : ℝ) (J : Set ℝ) (W : Set Y)
    (ja : a∈J) (jr : J⊆Icc (a-r) (a+r))
    (src : J×ˢW⊆F.source) (inside : MapsTo F (J×ˢW) U)
    (fclk : ∀ q∈F.source,τ (F q)=q.1)
    (move : ∀ t∈J,∀ y∈W,φ (t-a,F (a,y))=F (t,y)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    ∀ (k : U) (y : Y) (Y : y∈W),τ k.val∈J →
      p k=p ⟨F (a,y),inside ⟨ja,Y⟩⟩ → F (τ k.val,y)=k.val := by
  intro R p k y Y K image
  let t := τ k.val
  let x : U := ⟨F (a,y),inside ⟨ja,Y⟩⟩
  let z : U := ⟨F (t,y),inside ⟨K,Y⟩⟩
  have M : t-a∈Icc (-r) r := ⟨by linarith only [(jr K).1],by linarith only [(jr K).2]⟩
  have Q : p x=p z := Quotient.sound (show R.r x z from ⟨t-a,M,move t K y Y⟩)
  have eq : (p z,τ z.val)=(p k,τ k.val) :=
    Prod.ext (Q.symm.trans image.symm) (fclk (t,y) (src ⟨K,Y⟩))
  exact congrArg Subtype.val (actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk eq)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_short_class_and_clock_separate_the_labelled_source
#print axioms EMClassification.Tod4.actualS1_a_true_receiving_short_rectangle_recovers_every_old_anchor_in_its_own_transverse_class
