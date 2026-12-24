import TOD4_TOD5_S1_ACTUAL_TWO_BUFFERED_NATIVE_WEAK_CHARTS_GLUE_THEIR_CLOSED_CONTACTS_BY_THE_SAME_SHORT_CLASS_AND_TRUE_CLOCK
import TOD4_TOD5_S1_ACTUAL_NATIVE_CONTACT_OVERLAP_GERMS_CAN_BE_PROVED_ON_THE_ACTUAL_OPEN_TRANSVERSE_ROOM_WITHOUT_EXTENDING_THE_HEIGHT_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- One native weak contact chart over the actual open base span.
Its positive interval, closed height, and short trajectories
read the given original short quotient and the actual old sides. -/
structure ActualS1ShortClosedWeakRoom
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A))
    (D : Set Y) (P F E : Set X) where
  O : Set Y
  Oo : IsOpen O
  J : Set ℝ
  Jo : IsOpen J
  a : ℝ
  f : ℝ→Y→X
  lo : Y→ℝ
  hi : Y→ℝ
  h : Y→ℝ
  hC : ContinuousOn h (closure D∩O)
  γ : Y→U
  γC : ContinuousOn γ (closure D∩O)
  repr : ∀ y∈O,∃ u : f a y∈U,
    Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A) ⟨f a y,u⟩=e y
  motion : ∀ y∈O,∀ t∈J,f t y∈U∧τ (f t y)=t∧t-a∈Icc (-r) r∧φ (t-a,f a y)=f t y
  positive : ∀ y∈D∩O,
    lo y<hi y ∧ (∀ t∈J,t∈Ioo (lo y) (hi y)↔f t y∈E)∧h y∈Icc (lo y) (hi y)∧
    (∀ t∈Ioo (lo y) (hi y),t<h y→f t y∈P)∧(∀ t∈Ioo (lo y) (hi y),h y<t→f t y∈F)
  contact : ∀ y∈closure D∩O,(γ y).val=f (h y) y ∧
    Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A) (γ y)=e y

set_option maxHeartbeats 2800000 in
/-- There is no global extension of either local weak height.
Restrict the two actual rooms to their genuine open overlap. Their
short classes, the actual stationary clock, and one shared retained
old label then identify the entire closed-visible contact germ. -/
theorem actualS1_two_structured_true_weak_rooms_agree_on_their_whole_closed_germ_at_the_same_original_old_anchor
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (e : Y→Quotient (actualS1ShortLocalFlowSetoid U φ r A)) (D : Set Y) (P F E : Set X)
    (PF : Disjoint P F) (G H : ActualS1ShortClosedWeakRoom U φ r A τ e D P F E)
    (x : Y) (X : x∈closure D) (XO : x∈G.O∩H.O)
    (a : ℝ) (Ga : G.h x=a) (Ha : H.h x=a) (Ja : a∈G.J∩H.J) :
    ∀ᶠ y in 𝓝 x,y∈closure D→G.γ y=H.γ y := by
  let W := G.O∩H.O
  have Wo : IsOpen W := G.Oo.inter H.Oo
  let y₀ : W := ⟨x,XO⟩
  let D' := (Subtype.val : W→Y) ⁻¹' D
  have lift (y : W) : y.val∈closure D↔y∈closure D' :=
    actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      Subtype.val Wo.isOpenEmbedding_subtypeVal D y
  have Y₀ : y₀∈closure D' := (lift y₀).mp X
  let g (t : ℝ) (y : W) := G.f t y.val
  let h (t : ℝ) (y : W) := H.f t y.val
  let g₀ := G.lo∘(Subtype.val : W→Y)
  let g₁ := G.hi∘(Subtype.val : W→Y)
  let h₀ := H.lo∘(Subtype.val : W→Y)
  let h₁ := H.hi∘(Subtype.val : W→Y)
  let s := G.h∘(Subtype.val : W→Y)
  let s' := H.h∘(Subtype.val : W→Y)
  have sc : ContinuousOn s (closure D') :=
    actualS1_same_native_weak_height_is_continuous_on_the_visible_closure_of_every_actual_open_overlap
      D G.O W Wo inter_subset_left G.h G.hC
  have s'c : ContinuousOn s' (closure D') :=
    actualS1_same_native_weak_height_is_continuous_on_the_visible_closure_of_every_actual_open_overlap
      D H.O W Wo inter_subset_right H.h H.hC
  have same :=
    actualS1_two_buffered_true_native_weak_charts_have_the_same_closed_contact_on_the_original_short_class
      U φ r A τ clk D' y₀ Y₀ P F E PF G.J H.J G.Jo H.Jo G.a H.a g h g₀ g₁ h₀ h₁ s s' a sc s'c Ga Ha Ja
  have contacts := same
    (Eventually.of_forall (fun (y : W) (_ : y∈closure D')=>by
      obtain ⟨u,uR⟩ := G.repr y.val y.property.1
      obtain ⟨v,vR⟩ := H.repr y.val y.property.2
      exact ⟨u,v,uR.trans vR.symm,G.motion y.val y.property.1,H.motion y.val y.property.2⟩))
    (Eventually.of_forall (fun (y : W) (Y : y∈D')=>by
      obtain ⟨gp,gr,gh,gl,gu⟩ := G.positive y.val ⟨Y,y.property.1⟩
      obtain ⟨hp,hr,hh,hl,hu⟩ := H.positive y.val ⟨Y,y.property.2⟩
      exact ⟨gp,hp,gr,hr,gh,hh,gl,gu,hl,hu⟩))
  apply (actualS1_original_open_transverse_overlap_preserves_and_returns_the_same_closed_visible_germ
    W Wo D y₀ (fun y=>G.γ y=H.γ y)).mp
  filter_upwards [contacts] with y Y
  intro C
  obtain ⟨_,Q⟩ := Y C
  have P₀ := (G.contact y.val ⟨(lift y).mpr C,y.property.1⟩).1
  have P₁ := (H.contact y.val ⟨(lift y).mpr C,y.property.2⟩).1
  exact Subtype.ext (P₀.trans (Q.trans P₁.symm))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_structured_true_weak_rooms_agree_on_their_whole_closed_germ_at_the_same_original_old_anchor
