import TOD4_S1_ACTUAL_SHORT_VERTICAL_TRANSVERSAL_OPEN_CHART_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_VERTICAL_PRODUCT_COORDINATE_CAN_USE_ITS_ACTUAL_TEMPORAL_HEIGHT_WITHOUT_CHANGING_ORBITS_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The actual normalized first temporal clock enforces
injectivity of a section of its own short quotient. A quotient
return between distinct section points would have to use zero
true elapsed time. The open transverse quotient chart is
therefore paid by the genuine local product, not assumed. -/
theorem actualS1_exact_first_temporal_clock_makes_original_local_screen_an_open_quotient_chart
    {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (D : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ)
    (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (e : OpenPartialHomeomorph (ℝ×F) U)
    (I : Set ℝ) (V : Set F) (Io : IsOpen I) (Vo : IsOpen V)
    (S : I×ˢV⊆e.source) (t : ℝ) (T : t∈I)
    (realClock : ∀ s∈I,∀ y∈V,τ (e (s,y)).val=s)
    (short : ∀ s∈I,s-t∈Icc (-r) r)
    (step : ∀ s∈I,∀ y∈V,φ (s-t,(e (t,y)).val)=(e (s,y)).val) :
    let R := actualS1ShortLocalFlowSetoid U φ r D
    let p : U→Quotient R := Quotient.mk R
    IsOpenQuotientMap p→Topology.IsOpenEmbedding (fun y : V=>p (e (t,y.val))) := by
  intro R p O
  refine actualS1_original_short_vertical_transverse_slice_open_embedding p O e I V Io Vo S t T ?_ ?_
  · intro s S' y Y
    symm
    exact Quotient.sound (show R.r (e (t,y)) (e (s,y)) from ⟨s-t,short s S',step s S' y Y⟩)
  · intro y Y z Z J
    obtain ⟨s,S',E⟩ : ∃ s∈Icc (-r) r,φ (s,(e (t,y)).val)=(e (t,z)).val := Quotient.exact J
    have C := clock (e (t,y)).val (e (t,y)).property s S'
    rw [E,realClock t T z Z,realClock t T y Y] at C
    have s₀ : s=0 := by linarith only [C]
    rw [s₀,D.zero (e (t,y)).val (e (t,y)).property] at E
    have A : e (t,y)=e (t,z) := Subtype.ext E
    exact congrArg Prod.snd (e.injOn (S ⟨T,Y⟩) (S ⟨T,Z⟩) A)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_exact_first_temporal_clock_makes_original_local_screen_an_open_quotient_chart

