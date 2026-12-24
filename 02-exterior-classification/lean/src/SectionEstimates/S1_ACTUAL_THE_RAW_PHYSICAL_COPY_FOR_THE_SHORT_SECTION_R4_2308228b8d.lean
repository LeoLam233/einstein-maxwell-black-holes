import TOD4_TOD5_S1_ACTUAL_THE_REAL_WEAK_CONTACT_GERM_HAS_CANONICAL_LABEL_SUPPORT_EVEN_IF_A_DIFFERENT_HEIGHT_REACHES_AN_ARTIFICIAL_CAP_R6
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_WEAK_CONTACT_PRODUCES_ITS_OWN_INTERIOR_LABEL_AND_CANONICAL_SUPPORT_ON_THE_SAME_OPEN_BUFFER_R2

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2500000 in
/-- Convert the real native weak-height room in the copied spacetime
to exactly the canonical support input of the actual short-section
constructor. It uses the same first embedding and the actual
selected open copy D₀, not a replacement contact set. -/
theorem ClassificationInput.actualS1_same_raw_copied_weak_height_pays_canonical_contact_support_for_the_original_short_section
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (K C : Set (ActualS1OriginalLabel H)) (KC : C⊆interior K)
    (f : K→M) (FE : IsClosedEmbedding f)
    (Q : Set M) (Qo : IsOpen Q) (CQ : f '' (Subtype.val ⁻¹' C)⊆Q)
    (π : M→M) (back : ∀ z : K,f z∈Q→π (f z)=z.val.point)
    (D₀ : Set M) (DE : D₀=Q∩f '' (Subtype.val ⁻¹' (interior K∩{z : ActualS1OriginalLabel H|z.point∈H.outside})))
    (k : K) (kC : k.val∈C) (kQ : f k∈Q)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) Q) (p : SpaceModel) (a : ℝ)
    (U : Set Q) (r : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle
      ((fun z : SpaceModel×ℝ=>F (z.2,z.1)) ⁻¹' (Subtype.val ⁻¹' D₀ : Set Q))
      {z | (z.2,z.1)∈F.source∧z.2∈Ioo (a-r) (a+r)∧F (z.2,z.1)∈U} p a)
    (centre : F (a,p)=⟨f k,kQ⟩) :
    let Y : Set SpaceModel := {y | y∈ball p R.r∧R.lo y≤R.hi y}
    ∀ (pY : p∈Y) (h : Y→ℝ),Continuous h→h ⟨p,pY⟩=a→
    (∀ y : Y,h y∈Icc (R.lo y.val) (R.hi y.val))→
    (∀ y : Y,∀ t∈Ioo (R.lo y.val) (R.hi y.val),(F (t,y.val)).val∈D₀∧
      ∃ b : H.outside,b.val=π (F (t,y.val)).val∧(b∈H.cutComponent x.val↔h y=t)∧
        (t<h y→b∈S₀.past)∧(h y<t→b∈S₀.future))→
    (∀ y∈ball p R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ w∈Ioo (a-R.ρ) (a+R.ρ),
      t<w→Chronological H.g H.timeDirection (π (F (t,y)).val) (π (F (w,y)).val))→
    ∀ᶠ y in 𝓝 (⟨p,pY⟩ : Y),R.lo y.val<R.hi y.val→
      (F (h y,y.val)).val∈f '' (Subtype.val ⁻¹' (actualS1OriginalLabelledWeakSupport H x.val S₀)) := by
  intro Y pY h hC ha hw old comp
  let R' : ActualS1ExactVisibleNativeRectangle
      ((fun z : SpaceModel×ℝ=>(F (z.2,z.1)).val) ⁻¹' D₀) {z | (z.2,z.1)∈F.source} p a :=
    ⟨R.r,R.ρ,R.r_pos,R.ρ_pos,R.lo,R.hi,R.lowerFace,R.upperFace,fun _ Z=>(R.buffer Z).1,
      R.lo_smooth,R.hi_smooth,R.lower,R.upper,R.low_mem,R.high_mem,R.exact_side,R.natural⟩
  have A := H.actualS1_true_weak_contact_germ_over_its_old_anchor_recovers_its_canonical_original_support_inside_the_time_caps
    x S₀ K C KC f FE Q Qo CQ π back D₀ DE k kC kQ F p a R' centre Y rfl pY h hC ha hw old comp
  filter_upwards [A] with y Y
  intro gap
  obtain ⟨j,Hj⟩ := (Y gap).exists
  exact ⟨j,Hj.2.2,Hj.1⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_raw_copied_weak_height_pays_canonical_contact_support_for_the_original_short_section
