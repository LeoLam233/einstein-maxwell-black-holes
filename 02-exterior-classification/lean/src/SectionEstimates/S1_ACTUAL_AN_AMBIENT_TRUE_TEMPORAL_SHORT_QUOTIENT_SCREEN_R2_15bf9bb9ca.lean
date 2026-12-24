import TOD4_TOD5_S1_ACTUAL_TRUE_TRANSVERSE_SCREENS_GIVE_THE_SAME_SHORT_QUOTIENT_ITS_GENUINE_SMOOTH_LOCAL_ATLAS_R3

/-! Restrict one larger physical product to where its values lie inside
the real chosen short source. There is no endpoint quotient redefinition:
the induced native transversal still maps openly into exactly the given
short quotient and its inverse picks the original fixed-clock read. -/
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

set_option maxHeartbeats 2100000 in
theorem actualS1_a_real_ambient_clock_rectangle_inside_the_open_short_source_supplies_its_own_open_quotient_screen
    {X : Type*} [TopologicalSpace X] (U : Set X) (Uo : IsOpen U)
    (φ : ℝ×X → X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X → ℝ) (clock : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (Fclock : ∀ q∈F.source,τ (F q)=q.1) (a : ℝ)
    (J : Set ℝ) (Jo : IsOpen J) (AJ : a ∈ J)
    (V : Set SpaceModel) (Vo : IsOpen V) (y₀ : V)
    (B : J×ˢV ⊆ F.source) (BU : MapsTo F (J×ˢV) U)
    (short : ∀ t∈J,t-a∈Icc (-r) r)
    (move : ∀ t∈J,∀ y∈V,φ (t-a,F (a,y))=F (t,y)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U → Quotient R := Quotient.mk R
    let β (v : V) := p ⟨F (a,v.val),BU ⟨AJ,v.property⟩⟩
    IsOpenQuotientMap p →
      Topology.IsOpenEmbedding β ∧ ∃ e : OpenPartialHomeomorph (Quotient R) SpaceModel,
        e.source=range β ∧ e.target=V ∧ β y₀∈e.source ∧
        (∀ x : V,e (β x)=x.val)∧∀ x : V,e.symm x.val=β x := by
  intro R p β O
  let _ : Nonempty U := ⟨⟨F (a,y₀.val),BU ⟨AJ,y₀.property⟩⟩⟩
  let j := Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→X)
  let G := F.trans j.symm
  have jV (x : U) : j x=x.val :=
    congr_fun (Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val : U→X)) x
  have GS : J×ˢV ⊆ G.source := by
    intro q Q
    refine ⟨B Q,?_⟩
    change F q∈j.target
    let x : U := ⟨F q,BU Q⟩
    have hx : j x=F q := jV x
    exact hx ▸ j.map_source (mem_univ x)
  have GV (q : ℝ×SpaceModel) (Q : q∈J×ˢV) : (G q).val=F q := by
    change (j.symm (F q)).val=F q
    rw [← jV (j.symm (F q))]
    exact j.right_inv (GS Q).2
  have cG (t : ℝ) (T : t∈J) (y : SpaceModel) (Y : y∈V) :
      τ (G (t,y)).val=t := by rw [GV (t,y) ⟨T,Y⟩]; exact Fclock (t,y) (B ⟨T,Y⟩)
  have sG (t : ℝ) (T : t∈J) (y : SpaceModel) (Y : y∈V) :
      φ (t-a,(G (a,y)).val)=(G (t,y)).val := by
    rw [GV (a,y) ⟨AJ,Y⟩,GV (t,y) ⟨T,Y⟩]
    exact move t T y Y
  have E := actualS1_exact_first_temporal_clock_makes_original_local_screen_an_open_quotient_chart
    U φ r A τ clock G J V Jo Vo GS a AJ cG short sG O
  have eq : (fun y : V=>p (G (a,y.val)))=β := by
    funext y
    apply congrArg p
    exact Subtype.ext (GV (a,y.val) ⟨AJ,y.property⟩)
  rw [eq] at E
  exact ⟨E,actualS1_true_open_transverse_screen_gives_an_actual_open_quotient_coordinate_with_its_exact_inverse V Vo y₀ β E⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_a_real_ambient_clock_rectangle_inside_the_open_short_source_supplies_its_own_open_quotient_screen
