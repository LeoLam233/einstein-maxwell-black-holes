import TOD4_TOD5_S1_ACTUAL_THE_TRUE_WEAK_CONTACT_PRODUCES_ITS_OWN_INTERIOR_LABEL_AND_CANONICAL_SUPPORT_ON_THE_SAME_OPEN_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_EACH_TRUE_CLOSED_WEAK_HEIGHT_STAYS_IN_THE_UNCHANGED_SHORT_SOURCE_AFTER_ONE_OPEN_SCREEN_SHRINK
import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3000000 in
/-- Fix the centre height at the original old anchor, then shrink
transversely so the true weak contacts stay inside the actual
artificial time caps and inside the canonical label buffer.
A nearby contact on an active endpoint is genuinely not in the
open selected exterior because it is compared *inside* the native
time window. An artificial cap is never declared to be a horizon. -/
theorem ClassificationInput.actualS1_true_weak_contact_germ_over_its_old_anchor_recovers_its_canonical_original_support_inside_the_time_caps
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (K C : Set (ActualS1OriginalLabel H)) (KC : C⊆interior K)
    (f : K→M) (FE : IsClosedEmbedding f)
    (Q : Set M) (Qo : IsOpen Q) (CQ : f '' (Subtype.val ⁻¹' C)⊆Q)
    (π : M→M) (back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
    (D₀ : Set M) (DE : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : ActualS1OriginalLabel H|z.point∈H.outside})))
    (k : K) (kC : k.val∈C) (kQ : f k∈Q)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) Q) (p : SpaceModel) (a : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle
      ((fun z : SpaceModel×ℝ=>(F (z.2,z.1)).val) ⁻¹' D₀)
      {z | (z.2,z.1)∈F.source} p a)
    (centre : F (a,p)=⟨f k,kQ⟩)
    (Y : Set SpaceModel) (YE : Y={y | y∈ball p R.r∧R.lo y≤R.hi y})
    (pY : p∈Y) (h : Y→ℝ) (hC : Continuous h) (ha : h ⟨p,pY⟩=a)
    (hw : ∀ y : Y,h y∈Icc (R.lo y.val) (R.hi y.val))
    (old : ∀ y : Y,∀ t∈Ioo (R.lo y.val) (R.hi y.val),(F (t,y.val)).val∈D₀∧
      ∃ b : H.outside,b.val=π (F (t,y.val)).val∧(b∈H.cutComponent x.val↔h y=t)∧
        (t<h y→b∈S₀.past)∧(h y<t→b∈S₀.future))
    (compare : ∀ y∈ball p R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ w∈Ioo (a-R.ρ) (a+R.ρ),
      t<w→Chronological H.g H.timeDirection (π (F (t,y)).val) (π (F (w,y)).val)) :
    ∀ᶠ y in 𝓝 (⟨p,pY⟩ : Y),R.lo y.val<R.hi y.val →
      ∃! j : K,f j=(F (h y,y.val)).val ∧ j.val∈interior K∧
        j.val∈actualS1OriginalLabelledWeakSupport H x.val S₀ := by
  obtain ⟨B,Bo,CB,_,recover⟩ :=
    H.actualS1_true_weak_contact_in_the_original_open_buffer_recovers_its_own_interior_label_and_actual_canonical_support
      x S₀ K C KC f FE Q Qo CQ π back
  let z : Y := ⟨p,pY⟩
  let I := Ioo (a-R.ρ) (a+R.ρ)
  have za : h z=a := ha
  have aI : a∈I := ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
  have py : p∈ball p R.r := mem_ball_self R.r_pos
  have zF : (h z,z.val)∈F.source := by
    rw [za]
    exact R.buffer (show (p,a)∈ball p R.r×ˢI from ⟨py,aI⟩)
  have wC : Continuous (fun y : Y=>(h y,y.val)) := hC.prodMk continuous_subtype_val
  have FC : ContinuousAt (F : ℝ×SpaceModel→Q) (h z,z.val) :=
    F.continuousOn.continuousAt (F.open_source.mem_nhds zF)
  have FC' : ContinuousAt (fun y : Y=>F (h y,y.val)) z :=
    ContinuousAt.comp (g:=(F : ℝ×SpaceModel→Q)) (f:=fun y : Y=>(h y,y.val))
      (x:=z) FC (wC.continuousAt (x:=z))
  have FB : ContinuousAt (fun y : Y=>(F (h y,y.val)).val) z :=
    continuous_subtype_val.continuousAt.comp FC'
  have atB : (F (h z,z.val)).val∈B := by
    rw [za]
    change (F (a,p)).val∈B
    rw [centre]
    exact CB ⟨k,kC,rfl⟩
  have BH : ∀ᶠ y in 𝓝 z,(F (h y,y.val)).val∈B := FB.tendsto.eventually (Bo.mem_nhds atB)
  have TH : ∀ᶠ y in 𝓝 z,h y∈I := hC.continuousAt.tendsto.eventually (by rw [za]; exact isOpen_Ioo.mem_nhds aI)
  filter_upwards [BH,TH] with y By Ty
  intro gap
  have ySub : Y⊆ball p R.r := by
    rw [YE]
    exact fun _ h=>h.1
  have Y' : y.val∈ball p R.r := ySub y.property
  have I' : ∀ t∈Ioo (R.lo y.val) (R.hi y.val),t∈I := fun _ T=>
    ⟨(R.low_mem y.val Y').1.trans_lt T.1,T.2.trans_le (R.high_mem y.val Y').2⟩
  have src : (h y,y.val)∈F.source := R.buffer (show (y.val,h y)∈ball p R.r×ˢI from ⟨Y',Ty⟩)
  let v (t : ℝ) := (F (t,y.val)).val
  have Fc : ContinuousAt (F : ℝ×SpaceModel→Q) (h y,y.val) :=
    F.continuousOn.continuousAt (F.open_source.mem_nhds src)
  have cv : ContinuousAt (fun t : ℝ=>F (t,y.val)) (h y) :=
    ContinuousAt.comp (g:=(F : ℝ×SpaceModel→Q)) (f:=fun t : ℝ=>(t,y.val)) (x:=h y) Fc
      ((continuous_id.prodMk (continuous_const (y:=y.val))).continuousAt (x:=h y))
  have vc : ContinuousAt v (h y) :=
    continuous_subtype_val.continuousAt.comp cv
  have outside : (h y=R.lo y.val∨h y=R.hi y.val)→v (h y)∉D₀ := by
    intro E bad
    have sides' := (R.exact_side y.val Y' (h y) Ty).mp bad
    rcases E with E|E
    · exact (ne_of_gt sides'.1) E
    · exact (ne_of_lt sides'.2) E
  have old' (t : ℝ) (T : t∈Ioo (R.lo y.val) (R.hi y.val)) : v t∈D₀∧
      ∃ b : H.outside,b.val=π (v t)∧(b∈H.cutComponent x.val↔h y=t)∧
        (t<h y→b∈S₀.past)∧(h y<t→b∈S₀.future) := old y t T
  apply recover v (R.lo y.val) (R.hi y.val) (h y) gap (hw y) By vc
  · intro t T
    simpa only [←DE] using old' t T
  · simpa only [←DE] using outside
  · exact fun t T=>compare y.val Y' t (I' t T) (h y) Ty
  · exact fun t T=>compare y.val Y' (h y) Ty t (I' t T)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_weak_contact_germ_over_its_old_anchor_recovers_its_canonical_original_support_inside_the_time_caps
