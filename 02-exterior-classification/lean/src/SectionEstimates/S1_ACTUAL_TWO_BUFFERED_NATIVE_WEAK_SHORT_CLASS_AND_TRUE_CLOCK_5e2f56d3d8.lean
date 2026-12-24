import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_FLOW_CLASS_AND_ITS_CLOCK_RECOVER_THE_SAME_RETAINED_OLD_ANCHOR_IN_EVERY_RECEIVING_RECTANGLE
import TOD4_TOD5_S1_ACTUAL_TWO_CLOSED_NATIVE_CONTACT_GERMS_GLUE_WITHOUT_PUTTING_THE_CLIPPING_ROOTS_IN_THE_SHORT_SOURCE

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section

/-- Inside the actual short source a transverse class and the
real clock determine every receiving point, not only old anchors.
This allows the two clipped native boxes to compare exactly inside
their common true clock window without extending either box. -/
theorem actualS1_two_true_buffered_native_verticals_agree_on_their_overlap_by_original_class_and_clock
    {X : Type*} [TopologicalSpace X] (U : Set X) (φ : ℝ×X→X) (r : ℝ)
    (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (f g : ℝ→X) (J K : Set ℝ) (a b : ℝ)
    (fa : f a∈U) (gb : g b∈U) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    p ⟨f a,fa⟩=p ⟨g b,gb⟩ →
      (∀ t∈J,f t∈U∧τ (f t)=t∧t-a∈Icc (-r) r∧φ (t-a,f a)=f t) →
      (∀ t∈K,g t∈U∧τ (g t)=t∧t-b∈Icc (-r) r∧φ (t-b,g b)=g t) →
      ∀ t∈J∩K,f t=g t := by
  intro R p base reads reads' t T
  obtain ⟨fU,fT,faT,fM⟩ := reads t T.1
  obtain ⟨gU,gT,gbT,gM⟩ := reads' t T.2
  let f' : U := ⟨f t,fU⟩
  let g' : U := ⟨g t,gU⟩
  have ff : p ⟨f a,fa⟩=p f' := Quotient.sound (show R.r ⟨f a,fa⟩ f' from ⟨t-a,faT,fM⟩)
  have gg : p ⟨g b,gb⟩=p g' := Quotient.sound (show R.r ⟨g b,gb⟩ g' from ⟨t-b,gbT,gM⟩)
  have eq : (p f',τ f'.val)=(p g',τ g'.val) :=
    Prod.ext (ff.symm.trans (base.trans gg)) (fT.trans gT.symm)
  exact congrArg Subtype.val (actualS1_true_short_class_and_clock_separate_the_labelled_source U φ r A τ clk eq)

set_option maxHeartbeats 2300000 in
/-- Once both native weak heights are centered on the same retained
old label, the actual short-source charts glue the entire closed
visible contact germ. All class/time deductions are within the
unchanged short source, rather than across the larger time caps. -/
theorem actualS1_two_buffered_true_native_weak_charts_have_the_same_closed_contact_on_the_original_short_class
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (D : Set Y) (q : Y) (Q : q∈closure D)
    (P F E : Set X) (PF : Disjoint P F)
    (J K : Set ℝ) (Jo : IsOpen J) (Ko : IsOpen K)
    (a b : ℝ) (f g : ℝ→Y→X) (lo hi lo' hi' s s' : Y→ℝ) (h : ℝ)
    (sc : ContinuousOn s (closure D)) (s'c : ContinuousOn s' (closure D))
    (s₀ : s q=h) (s'₀ : s' q=h) (hK : h∈J∩K) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U→Quotient R := Quotient.mk R
    (∀ᶠ y in 𝓝 q,y∈closure D→
      ∃ (fa : f a y∈U) (gb : g b y∈U),p ⟨f a y,fa⟩=p ⟨g b y,gb⟩ ∧
        (∀ t∈J,f t y∈U∧τ (f t y)=t∧t-a∈Icc (-r) r∧φ (t-a,f a y)=f t y) ∧
        (∀ t∈K,g t y∈U∧τ (g t y)=t∧t-b∈Icc (-r) r∧φ (t-b,g b y)=g t y)) →
    (∀ᶠ y in 𝓝 q,y∈D→
      lo y<hi y∧lo' y<hi' y∧
      (∀ t∈J,t∈Ioo (lo y) (hi y)↔f t y∈E)∧
      (∀ t∈K,t∈Ioo (lo' y) (hi' y)↔g t y∈E)∧
      s y∈Icc (lo y) (hi y)∧s' y∈Icc (lo' y) (hi' y)∧
      (∀ t∈Ioo (lo y) (hi y),t<s y→f t y∈P)∧
      (∀ t∈Ioo (lo y) (hi y),s y<t→f t y∈F)∧
      (∀ t∈Ioo (lo' y) (hi' y),t<s' y→g t y∈P)∧
      (∀ t∈Ioo (lo' y) (hi' y),s' y<t→g t y∈F)) →
    ∀ᶠ y in 𝓝 q,y∈closure D→s y=s' y∧f (s y) y=g (s' y) y := by
  intro R p pr pos
  apply actualS1_shared_original_centre_height_glues_both_closed_true_weak_contacts_without_common_clipping_roots
    D q Q P F E PF J K Jo Ko f g lo hi lo' hi' s s' h sc s'c s₀ s'₀ hK pos
  filter_upwards [pr] with y P
  intro Y
  obtain ⟨fa,gb,base,reads,reads'⟩ := P Y
  exact actualS1_two_true_buffered_native_verticals_agree_on_their_overlap_by_original_class_and_clock
    U φ r A τ clk (fun t=>f t y) (fun t=>g t y) J K a b fa gb base reads reads'

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_two_true_buffered_native_verticals_agree_on_their_overlap_by_original_class_and_clock
#print axioms EMClassification.Tod4.actualS1_two_buffered_true_native_weak_charts_have_the_same_closed_contact_on_the_original_short_class
