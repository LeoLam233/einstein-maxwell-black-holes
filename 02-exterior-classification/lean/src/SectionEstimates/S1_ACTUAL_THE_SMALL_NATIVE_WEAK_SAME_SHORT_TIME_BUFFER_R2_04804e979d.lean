import TOD4_TOD5_S1_ACTUAL_THE_BUFFERED_TRUE_WEAK_RECTANGLE_COMPARES_EVERY_PAIR_OF_ITS_OWN_ORIGINAL_VERTICAL_HEIGHTS
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_NATIVE_CATALOGUE_PAYS_CONTINUOUS_OLD_CLOCKS_AND_TRUE_PHYSICAL_INVERSE_ROOMS_ALONG_EACH_CONTACT_R3
import TOD4_TOD5_S1_ACTUAL_THE_SMALL_WEAK_HEIGHT_RECTANGLE_AND_ITS_ORIGINAL_LARGE_PRODUCT_READ_THE_SAME_POSITIVE_VISIBLE_SCREEN_R3
import TOD4_TOD5_S1_ACTUAL_A_RETAINED_LABEL_PINS_THE_TRUE_WEAK_HEIGHT_USING_ONLY_ITS_SMALL_SHARED_CLOCK_BUFFER_R2

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X] [T2Space X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2500000 in
/-- The weak rectangle's entire open clock slab is physically in
the chosen original source, not just its midpoint. Its own width
fits in the actual long-flow budget. Therefore every pair of
ordered times in this slab has the required original chronology. -/
theorem ClassificationInput.actualS1_same_native_catalogue_and_buffered_small_weak_rectangle_supply_all_true_chronology_in_the_actual_short_source
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (πC : Continuous π)
    (τ : X→ℝ) (V : (z : M)→TVec z)
    (B : Set X) (b : ℝ) (b₀ : 0<b) (Φ : X×ℝ→X) (LC : ContinuousOn Φ (B×ˢIcc (-b) b))
    (zero : ∀ x∈B,Φ (x,0)=x)
    (native : ∀ x∈B,∃ N : ActualS1PhysicalTemporalNativeRoom π τ V,
      ∀ t∈Ioo (-b) b,N.readsArc (fun s=>Φ (x,s)) t)
    (order : ∀ x∈B,∀ t∈Icc (-b) b,0<t→Chronological H.g H.timeDirection (π x) (π (Φ (x,t))))
    (D : Set X) (x₀ : X) (G : ActualS1TrueFirstCatalogueEntry H π τ V D x₀)
    (p : SpaceModel) (a r : ℝ) (rB : 2*r≤b)
    (U : Set X) (UB : U⊆B)
    (R : ActualS1ExactVisibleNativeRectangle
      ((fun q : SpaceModel×ℝ=>G.box.F (q.2,q.1)) ⁻¹' D)
      {q | (q.2,q.1)∈G.box.F.source∧q.2∈Ioo (a-r) (a+r)∧G.box.F (q.2,q.1)∈U} p a) :
    (∀ y∈ball p R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),G.box.F (t,y)∈U) ∧
    ∀ y∈ball p R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
      Φ (G.box.F (t,y),s-t)=G.box.F (s,y) ∧
      Chronological H.g H.timeDirection (π (G.box.F (t,y))) (π (G.box.F (s,y))) := by
  let J := Ioo (a-R.ρ) (a+R.ρ)
  have Ws : ball p R.r×ˢJ⊆{q : SpaceModel×ℝ |
      (q.2,q.1)∈G.box.F.source ∧ q.2∈Ioo (a-r) (a+r)∧G.box.F (q.2,q.1)∈U} := R.buffer
  have rr₀ : 0<r := by
    have aJ : a∈J := ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
    have h : a∈Ioo (a-r) (a+r) := (Ws (a:=(p,a)) ⟨mem_ball_self R.r_pos,aJ⟩).2.1
    linarith only [h.1]
  have rρ : R.ρ≤r := by
    by_contra! g
    have tJ : a+r∈J := ⟨by linarith only [rr₀,R.ρ_pos],by linarith only [g]⟩
    have tT : a+r∈Ioo (a-r) (a+r) := (Ws (a:=(p,a+r)) ⟨mem_ball_self R.r_pos,tJ⟩).2.1
    exact (lt_irrefl _) tT.2
  have src : J×ˢball p R.r⊆G.box.F.source :=
    fun q Q=>(Ws (a:=(q.2,q.1)) ⟨Q.2,Q.1⟩).1
  have room : MapsTo G.box.F (J×ˢball p R.r) B :=
    fun q Q=>UB (Ws (a:=(q.2,q.1)) ⟨Q.2,Q.1⟩).2.2
  have Vw : a+R.ρ-(a-R.ρ)≤b := by linarith only [rρ,rB]
  exact ⟨(fun y Y t T=>(Ws (a:=(y,t)) ⟨Y,T⟩).2.2),
    H.actualS1_a_buffered_true_receiving_rectangle_compares_all_its_physical_vertical_heights_inside_the_one_original_long_clock
      π πC τ V B b b₀ Φ LC zero native order G.box.F G.N (a-R.ρ) (a+R.ρ) (ball p R.r)
      src room Vw (fun t T y Y=>(G.reads (t,y) (src ⟨T,Y⟩)).2.2.2.1)⟩

omit [T2Space X] in
set_option maxHeartbeats 1700000 in
/-- The small chart's weak height at a genuine retained old label
is exactly that label's clock, even if one root is a computational
cap. Chronology is required only inside the true small rectangle. -/
theorem ClassificationInput.actualS1_genuine_old_anchor_pins_the_actual_small_weak_height_before_canonical_support_is_checked
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (K : k∈closure (H.otherEndActualSeparatedOriginalCut x.val))
    (π : X→M) (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (D : Set X) (U : Set (SpaceModel×ℝ)) (p : SpaceModel) (a w : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle ((fun z : SpaceModel×ℝ=>F (z.2,z.1)) ⁻¹' D) U p a)
    (read : π (F (a,p))=k.point) (W : w∈Icc (R.lo p) (R.hi p))
    (old : ∀ t∈Ioo (R.lo p) (R.hi p),∃ b : H.outside,b.val=π (F (t,p))∧
      (t<w→b∈S₀.past)∧(w<t→b∈S₀.future))
    (comp : ∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
      Chronological H.g H.timeDirection (π (F (t,p))) (π (F (s,p)))) :
    w=a := by
  have X : p∈ball p R.r := mem_ball_self R.r_pos
  have sub : Ioo (R.lo p) (R.hi p)⊆Ioo (a-R.ρ) (a+R.ρ) := fun _ Q=>
    ⟨(R.low_mem p X).1.trans_lt Q.1,Q.2.trans_le (R.high_mem p X).2⟩
  have A : a∈Ioo (a-R.ρ) (a+R.ρ) := ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
  exact H.actualS1_any_retained_original_label_pins_the_same_visible_weak_height_in_its_true_clock_interval
    x S₀ k K (fun t=>π (F (t,p))) (R.lo p) (R.hi p) w a W
    (actualS1_native_small_exact_four_shapes_keep_their_original_old_clock_between_their_own_roots _ U p a R)
    read (fun t Q=>comp t (sub Q) a A) (fun t Q=>comp a A t (sub Q)) old

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_catalogue_and_buffered_small_weak_rectangle_supply_all_true_chronology_in_the_actual_short_source
#print axioms EMClassification.ClassificationInput.actualS1_genuine_old_anchor_pins_the_actual_small_weak_height_before_canonical_support_is_checked
