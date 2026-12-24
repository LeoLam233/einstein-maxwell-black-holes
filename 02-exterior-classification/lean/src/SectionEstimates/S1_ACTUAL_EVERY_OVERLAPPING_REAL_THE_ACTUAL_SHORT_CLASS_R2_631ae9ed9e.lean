import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SHORT_FLOW_CLASS_AND_ITS_CLOCK_RECOVER_THE_SAME_RETAINED_OLD_ANCHOR_IN_EVERY_RECEIVING_RECTANGLE
import TOD4_TOD5_S1_ACTUAL_THE_SAME_RETAINED_LABEL_IN_EVERY_RECEIVING_TRUE_RECTANGLE_PINS_ITS_ACTUAL_WEAK_HEIGHT_R3
import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2400000 in
/-- Given any actual retained old label in the same original short
class, a receiving weak chart reads that label at its own clock.
Both the weak height and the source point agree. This is the
overlap-anchor theorem, not just a statement about the chart's
chosen initial centre or the ambient spacetime projection. -/
theorem ClassificationInput.actualS1_every_receiving_short_weak_chart_pins_the_common_original_old_anchor_in_height_and_in_the_true_source
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (K : k∈closure (H.otherEndActualSeparatedOriginalCut x.val))
    (π : X→M) (U D : Set X) (φ : ℝ×X→X) (r : ℝ)
    (T : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (Fclk : ∀ q∈F.source,τ (F q)=q.1)
    (p : SpaceModel) (a : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle ((fun q : SpaceModel×ℝ=>F (q.2,q.1)) ⁻¹' D)
      {q | (q.2,q.1)∈F.source ∧ q.2∈Ioo (a-r) (a+r) ∧ F (q.2,q.1)∈U} p a)
    (u : U) (uD : u.val∈closure D) (uP : π u.val=k.point)
    (y : SpaceModel) (Y : y∈ball p R.r) (h : ℝ) (Hh : h∈Icc (R.lo y) (R.hi y))
    (tI : τ u.val∈Ioo (a-R.ρ) (a+R.ρ))
    (base : F (a,y)∈U)
    (move : ∀ t∈Ioo (a-R.ρ) (a+R.ρ),φ (t-a,F (a,y))=F (t,y))
    (comp : ∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
      Chronological H.g H.timeDirection (π (F (t,y))) (π (F (s,y))))
    (signs : ∀ t∈Ioo (R.lo y) (R.hi y),∃ b : H.outside,b.val=π (F (t,y))∧
      (t<h→b∈S₀.past)∧(h<t→b∈S₀.future)) :
    let A := actualS1ShortLocalFlowSetoid U φ r T
    let q : U→Quotient A := Quotient.mk A
    q u=q ⟨F (a,y),base⟩ →
    h=τ u.val∧F (h,y)=u.val := by
  intro A q qClass
  let J := Ioo (a-R.ρ) (a+R.ρ)
  let W := ball p R.r
  have aJ : a∈J := ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
  have src (z : ℝ×SpaceModel) (Z : z∈J×ˢW) :
      z∈F.source∧z.1∈Ioo (a-r) (a+r)∧F z∈U :=
    R.buffer (show (z.2,z.1)∈W×ˢJ from ⟨Z.2,Z.1⟩)
  have jr : J⊆Icc (a-r) (a+r) := fun t TT=>Ioo_subset_Icc_self (src (t,y) ⟨TT,Y⟩).2.1
  let W₀ : Set SpaceModel := {y}
  have small : W₀⊆W := singleton_subset_iff.mpr Y
  have anchor := actualS1_a_true_receiving_short_rectangle_recovers_every_old_anchor_in_its_own_transverse_class
    U φ r T τ clk F a J W₀ aJ jr (fun z Z=>(src z ⟨Z.1,small Z.2⟩).1)
    (fun z Z=>(src z ⟨Z.1,small Z.2⟩).2.2)
    Fclk (fun t TT z Z=>by
      have E : z=y := mem_singleton_iff.mp Z
      subst z
      exact move t TT) u y (mem_singleton y) tI qClass
  have rect (t : ℝ) (Tt : t∈J) (y : SpaceModel) (Yt : y∈W) :
      F (t,y)∈D↔R.lo y<t∧t<R.hi y := R.exact_side y Yt t Tt
  have uclose : F (τ u.val,y)∈closure D := by rw [anchor]; exact uD
  have Rclose := actualS1_same_selected_exterior_closure_in_a_true_temporal_product_reads_its_closed_visible_interval
    F D J W isOpen_Ioo isOpen_ball (fun z Z=>(src z Z).1) R.lo R.hi
    R.lo_smooth.continuousOn R.hi_smooth.continuousOn rect (τ u.val) y tI Y uclose
  have sub : Ioo (R.lo y) (R.hi y)⊆J := fun _ T=>
    ⟨(R.low_mem y Y).1.trans_lt T.1,T.2.trans_le (R.high_mem y Y).2⟩
  have P : π (F (τ u.val,y))=k.point := (congrArg π anchor).trans uP
  have h_eq := H.actualS1_any_retained_original_label_pins_the_same_visible_weak_height_in_its_true_clock_interval
    x S₀ k K (fun t=>π (F (t,y))) (R.lo y) (R.hi y) h (τ u.val) Hh Rclose P
    (fun t T=>comp t (sub T) (τ u.val) tI) (fun t T=>comp (τ u.val) tI t (sub T)) signs
  exact ⟨h_eq,by rw [h_eq]; exact anchor⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_every_receiving_short_weak_chart_pins_the_common_original_old_anchor_in_height_and_in_the_true_source
