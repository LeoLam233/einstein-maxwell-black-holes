import TOD4_TOD5_S1_ACTUAL_THE_TRUE_CLOCK_ANNULUS_AND_BOTH_PHYSICAL_RIMS_GLUE_THE_FINAL_BLEND_TO_ITS_OWN_ORIGINAL_DOC_SIDES_R2
import TOD4_TOD5_S1_ACTUAL_THE_REAL_RETURNED_CLOSED_INTERFACE_DIFFERS_FROM_ITS_OLD_CUT_ONLY_INSIDE_THE_SAME_PHYSICAL_BAND_R3
import TOD4_TOD5_S1_ACTUAL_THE_DISTINGUISHED_TRUE_ACAUSAL_CUT_KEEPS_THE_ORIGINAL_TAIL_AND_ITS_EXACT_TRUNCATED_SEPARATED_CLOSURE_IS_COMPACT_R4
import TOD4_TOD5_S1_ACTUAL_THE_RETAINED_ORIGINAL_OLD_CUT_SIDES_ALREADY_HAVE_THEIR_OWN_STRICT_PHYSICAL_CLOCKS

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 5500000 in
/-- The actual final smooth crossing clocks go onto the
original retained side cover. The unchanged far tail stays
on the new interface. Taking its component gives a closed
acausal cut with genuine compact truncated separated
closure. The statement records the remaining geometric input:
actual final-height clocks on the real band, not a substitute
weak graph at those points. -/
theorem ClassificationInput.actualS1_the_real_final_clock_band_and_unchanged_tail_yield_a_closed_acausal_component_with_compact_separated_truncation
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (D : ActualS1RetainedOriginalSides H x.val) {Y : Type*} [TopologicalSpace Y]
    (R : Set H.outside) (Ro : IsOpen R) (b : H.outside→Y) (bC : ContinuousOn b R)
    (V : Set Y) (Vo : IsOpen V) (ρ : ℝ) (ρ₀ : 0<ρ) (o n : H.outside→ℝ)
    (oC : ContinuousOn o R) (nC : ContinuousOn n R)
    (Tail : Set H.outside) (t₀ : H.outside) (T₀ : t₀∈Tail) (TC : IsPreconnected Tail)
    (TO : Tail⊆H.cutComponent x.val) (L K : Set M) (Lc : IsCompact L) (Kc : IsCompact K)
    (oldB : ∀ z∈H.cutComponent x.val \ Tail,z.val∈K) :
    let W : Set H.outside := R∩b⁻¹' V∩{x | |o x|<ρ}
    closure W⊆R → Disjoint Tail W → (∀ z∈W,z.val∈L) →
    (∀ z∈W,(o z<0↔z∈D.past)∧(0<o z↔z∈D.future)) →
    (∀ z∈closure W,|n z-o z|≤ρ/3) →
    (∀ z∈closure W,b z∈frontier V→(o z<0∧n z<0)∨(0<o z∧0<n z)∨n=ᶠ[𝓝 z]o) →
    (∀ z∈W,n z=0→ActualS1LocalPhysicalSideClock H (W∩{y|n y<0}) (W∩{y|0<n y}) z) →
    ∃ (G P' F' : Set H.outside),
      IsClosed G∧IsOpen P'∧IsOpen F'∧G=(P'∪F')ᶜ∧G⊆W∪H.cutComponent x.val∧
      let S₁ := connectedComponentIn G t₀
      IsClosed S₁∧Tail⊆S₁∧
      (∀ x y : H.outside,x∈S₁→y∈S₁→CausalIn H.g H.timeDirection H.outside x y→x=y)∧
      IsCompact (closure (actualS1OriginalInteriorLabels H (S₁ \ Tail)))∧
      ∀ z∈S₁,ActualS1LocalPhysicalSideClock H P' F' z := by
  intro W WR TW newB sides err rim new
  obtain ⟨Wo,near⟩ := actualS1_true_time_annulus_and_transverse_rim_prices_pay_original_side_agreement_near_the_whole_band_frontier
    R Ro b bC V Vo ρ ρ₀ o n oC nC D.past D.future WR sides err rim
  obtain ⟨J,P',F',G,_,Po,Fo,GC,cover,keep,_,cut,_,_,unchanged,clock,acausal⟩ :=
    H.actualS1_gluing_the_actual_new_and_old_physical_clocks_keeps_the_exact_open_cover_and_records_where_new_points_can_occur
      W D.past D.future n Wo D.past_open D.future_open D.disjoint
      (nC.mono (fun _ Z=>Z.1.1)) near
      (H.actualS1_its_retained_original_old_cut_sides_already_have_their_actual_local_strict_physical_clocks x.val D) new
  have back : (D.past∪D.future)ᶜ⊆H.cutComponent x.val := by
    intro z Z
    have U : z∈D.past∪D.future∪H.cutComponent x.val := by rw [D.cover]; exact mem_univ _
    exact U.elim (fun I=>(Z I).elim) id
  have Gkeep := keep.trans (union_subset_union_right W back)
  have TailG : Tail⊆G := by
    intro z Z
    have I : z∈J := by
      have Q : z∈W∪J := by rw [cover]; exact mem_univ _
      exact Q.elim (fun E=>(Set.disjoint_left.mp TW Z E).elim) id
    exact (unchanged z I).2.2.mpr
      ⟨fun q=>Set.disjoint_left.mp D.past_cut q (TO Z),fun q=>Set.disjoint_left.mp D.future_cut q (TO Z)⟩
  obtain ⟨closed,kept,ac,compact⟩ :=
    H.actualS1_the_actual_distinguished_acausal_component_has_its_original_tail_and_compact_truncated_labelled_closure
      G W (H.cutComponent x.val) Tail GC t₀ T₀ TC TailG Gkeep acausal L K Lc Kc newB oldB
  refine ⟨G,P',F',GC,Po,Fo,cut,Gkeep,closed,kept,ac,compact,?_⟩
  intro z Z
  exact clock z (connectedComponentIn_subset G t₀ Z)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_real_final_clock_band_and_unchanged_tail_yield_a_closed_acausal_component_with_compact_separated_truncation
