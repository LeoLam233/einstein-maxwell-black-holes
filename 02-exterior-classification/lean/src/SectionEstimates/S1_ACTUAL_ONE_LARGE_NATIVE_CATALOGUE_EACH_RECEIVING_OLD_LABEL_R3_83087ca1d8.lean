import TOD4_TOD5_S1_ACTUAL_ONE_RAW_SELECTED_LABEL_PAYS_ITS_STRUCTURED_LARGE_NATIVE_CATALOGUE_ENTRY_WITH_THE_TRUE_FUTURE_COLUMN
import TOD4_TOD5_S1_ACTUAL_THE_SMALL_WEAK_HEIGHT_RECTANGLE_AND_ITS_ORIGINAL_LARGE_PRODUCT_READ_THE_SAME_POSITIVE_VISIBLE_SCREEN_R3
import TOD4_TOD5_S1_ACTUAL_ONE_FULL_REAL_SELECTED_VISIBLE_RECTANGLE_PRODUCES_ITS_OWN_CONTINUOUS_WEAK_HEIGHT_R2

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 3100000 in
/-- Each actual larger native product can be recentered at every
retained old label it receives. It constructs a continuous weak
height on its own real closed-visible half screen in any requested
first-copy buffer, and does not change the true positive screen. -/
theorem ClassificationInput.actualS1_native_catalogue_entry_constructs_a_true_local_weak_height_at_each_own_receiving_old_anchor
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (S₀ : ActualS1RetainedOriginalSides H x.val)
    (π : X→M) (τ : X→ℝ) (V : (z : M)→TVec z) (D : Set X) (DX : MapsTo π D H.outside)
    (x₀ : X) (C : ActualS1TrueFirstCatalogueEntry H π τ V D x₀)
    (a : ℝ) (y₀ : SpaceModel) (Y : y₀∈C.box.V)
    (clock : a∈Ioo (C.box.a-2*C.box.d) (C.box.a+2*C.box.d))
    (old : a∈Icc (C.box.lo y₀) (C.box.hi y₀))
    (U : Set (SpaceModel×ℝ)) (U₀ : U∈𝓝 (y₀,a)) :
    let G := C.box
    let D' := (fun z : SpaceModel×ℝ=>G.F (z.2,z.1)) ⁻¹' D
    let B := G.V×ˢIoo (G.a-2*G.d) (G.a+2*G.d)
    ∃ R : ActualS1ExactVisibleNativeRectangle D' (U∩B) y₀ a,
      a∈Icc (R.lo y₀) (R.hi y₀) ∧
      (∃ W : Set SpaceModel,IsOpen W∧y₀∈W∧W⊆ball y₀ R.r∩G.V∧
        ∀ y∈W,(R.lo y<R.hi y↔G.lo y<G.hi y)) ∧
      let Y' : Set SpaceModel := {y | y∈ball y₀ R.r∧R.lo y≤R.hi y}
      ∃ h : Y'→ℝ,Continuous h∧∀ y : Y',
        h y∈Icc (R.lo y.val) (R.hi y.val) ∧
        ∀ t∈Ioo (R.lo y.val) (R.hi y.val),G.F (t,y.val)∈D∧
          ∃ b : H.outside,b.val=π (G.F (t,y.val))∧
            (b∈H.cutComponent x.val↔h y=t)∧(t<h y→b∈S₀.past)∧(h y<t→b∈S₀.future) := by
  intro G D' B
  have B₀ : B∈𝓝 (y₀,a) := (G.Vo.prod isOpen_Ioo).mem_nhds ⟨Y,clock⟩
  have Lo : ∀ᶠ y in 𝓝 y₀,ContDiffAt ℝ ∞ G.lo y :=
    (G.Vo.eventually_mem Y).mono fun y Y=>C.loSmooth.contDiffAt (G.Vo.mem_nhds Y)
  have Hi : ∀ᶠ y in 𝓝 y₀,ContDiffAt ℝ ∞ G.hi y :=
    (G.Vo.eventually_mem Y).mono fun y Y=>C.hiSmooth.contDiffAt (G.Vo.mem_nhds Y)
  have rect : ∀ᶠ q in 𝓝 (y₀,a),q∈D'↔G.lo q.1<q.2∧q.2<G.hi q.1 :=
    (show ∀ᶠ q in 𝓝 (y₀,a),q∈B from B₀).mono fun q Q=>G.rectangle q.2 Q.2 q.1 Q.1
  obtain ⟨_,make⟩ :=
    actualS1_true_large_exact_rectangle_recenters_at_any_closed_gap_clock_and_can_then_be_shrunk_inside_any_actual_buffer
      D' y₀ a G.lo G.hi old Lo Hi (C.simple y₀ Y) rect
  obtain ⟨R⟩ := make (U∩B) (inter_mem U₀ B₀)
  let R₁ : ActualS1ExactVisibleNativeRectangle D' B y₀ a :=
    ⟨R.r,R.ρ,R.r_pos,R.ρ_pos,R.lo,R.hi,R.lowerFace,R.upperFace,fun _ Q=>(R.buffer Q).2,
      R.lo_smooth,R.hi_smooth,R.lower,R.upper,R.low_mem,R.high_mem,R.exact_side,R.natural⟩
  let R₂ : ActualS1ExactVisibleNativeRectangle D' {q | (q.2,q.1)∈G.F.source} y₀ a :=
    ⟨R.r,R.ρ,R.r_pos,R.ρ_pos,R.lo,R.hi,R.lowerFace,R.upperFace,fun q Q=>by
      have Bq : q∈B := (R.buffer Q).2
      exact G.src ⟨Bq.2,Bq.1⟩,
      R.lo_smooth,R.hi_smooth,R.lower,R.upper,R.low_mem,R.high_mem,R.exact_side,R.natural⟩
  refine ⟨R,actualS1_native_small_exact_four_shapes_keep_their_original_old_clock_between_their_own_roots D' (U∩B) y₀ a R,
    actualS1_small_weak_rectangle_reads_the_same_positive_gaps_as_its_genuine_large_product
      D τ G y₀ a Y old R₁,?_⟩
  exact H.actualS1_one_genuine_selected_visible_rectangle_builds_its_continuous_own_weak_height
    x S₀ π D DX C.N.p y₀ a G.F C.F R₂ (fun z Z=>(C.reads z Z).2.1)
    (fun z Z=>⟨(C.reads z Z).2.2.2.2.1,(C.reads z Z).2.2.1⟩)
    (fun z Z=>(C.reads z Z).2.2.2.2.2)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_native_catalogue_entry_constructs_a_true_local_weak_height_at_each_own_receiving_old_anchor
