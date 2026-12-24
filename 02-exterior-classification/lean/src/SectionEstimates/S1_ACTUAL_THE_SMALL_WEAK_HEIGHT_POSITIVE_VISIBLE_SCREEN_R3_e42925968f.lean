import TOD4_TOD5_S1_ACTUAL_THE_SAME_LARGE_RECTANGLE_RECENTERS_AS_A_TRUE_FOUR_SHAPE_AT_ANY_RETAINED_OLD_CLOCK_R2
import TOD4_TOD5_S1_ACTUAL_THE_FINITE_LARGE_EXACT_RECTANGLES_PAY_ONE_UNIFORM_RECENTERED_SHORT_INTERVAL_AND_ITS_SAME_ROOT_ANCHOR_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section

/-- In the smaller buffered rectangle, the true larger vertical gap
need only intersect the small working clock, and still determines
exactly the positive visible screen of the clipped weak height. -/
theorem actualS1_small_weak_rectangle_reads_the_same_positive_gaps_as_its_genuine_large_product
    {X : Type*} [TopologicalSpace X] (D : Set X) (τ : X→ℝ)
    (G : ActualS1LargeExactClockRectangle (Y:=SpaceModel) D τ)
    (y₀ : SpaceModel) (a : ℝ) (Y₀ : y₀∈G.V) (old : a∈Icc (G.lo y₀) (G.hi y₀))
    (R : ActualS1ExactVisibleNativeRectangle
      ((fun z : SpaceModel×ℝ=>G.F (z.2,z.1)) ⁻¹' D)
      (G.V×ˢIoo (G.a-2*G.d) (G.a+2*G.d)) y₀ a) :
    ∃ W : Set SpaceModel,IsOpen W∧y₀∈W∧W⊆ball y₀ R.r∩G.V∧
      ∀ y∈W,(R.lo y<R.hi y↔G.lo y<G.hi y) := by
  have I₀ : a-R.ρ<a := by linarith only [R.ρ_pos]
  have I₁ : a<a+R.ρ := by linarith only [R.ρ_pos]
  have Lo : ∀ᶠ y in 𝓝 y₀,G.lo y<a+R.ρ :=
    ((G.lc y₀ Y₀).continuousAt (G.Vo.mem_nhds Y₀)).tendsto.eventually
      (Iio_mem_nhds (old.1.trans_lt I₁))
  have Hi : ∀ᶠ y in 𝓝 y₀,a-R.ρ<G.hi y :=
    ((G.hc y₀ Y₀).continuousAt (G.Vo.mem_nhds Y₀)).tendsto.eventually
      (Ioi_mem_nhds (I₀.trans_le old.2))
  have C : ∀ᶠ y in 𝓝 y₀,y∈ball y₀ R.r∩G.V :=
    ((isOpen_ball.inter G.Vo).mem_nhds ⟨mem_ball_self R.r_pos,Y₀⟩)
  obtain ⟨W,H,Wo,yW⟩ := _root_.mem_nhds_iff.mp (C.and (Lo.and Hi))
  refine ⟨W,Wo,yW,fun _ T=>(H T).1,?_⟩
  intro y Y
  obtain ⟨⟨YR,YG⟩,l,h⟩ := H Y
  have Gsame (t : ℝ) (T : t∈Ioo (a-R.ρ) (a+R.ρ)) :
      t∈Ioo (R.lo y) (R.hi y)↔t∈Ioo (G.lo y) (G.hi y) := by
    have T' := (R.buffer (show (y,t)∈ball y₀ R.r×ˢIoo (a-R.ρ) (a+R.ρ) from ⟨YR,T⟩)).2
    exact (R.exact_side y YR t T).symm.trans (G.rectangle t T' y YG)
  constructor
  · intro gap
    obtain ⟨t,T⟩ := exists_between gap
    have T' : t∈Ioo (a-R.ρ) (a+R.ρ) :=
      ⟨(R.low_mem y YR).1.trans_lt T.1,T.2.trans_le (R.high_mem y YR).2⟩
    have D' := (Gsame t T').mp T
    exact D'.1.trans D'.2
  · intro gap
    have B : max (G.lo y) (a-R.ρ)<min (G.hi y) (a+R.ρ) :=
      max_lt_iff.mpr ⟨lt_min gap l,lt_min h (I₀.trans I₁)⟩
    obtain ⟨t,T⟩ := exists_between B
    have T' : t∈Ioo (a-R.ρ) (a+R.ρ) :=
      ⟨(le_max_right _ _).trans_lt T.1,T.2.trans_le (min_le_right _ _)⟩
    have D' := (Gsame t T').mpr
      ⟨(le_max_left _ _).trans_lt T.1,T.2.trans_le (min_le_left _ _)⟩
    exact D'.1.trans D'.2

/-- Every exact small rectangle from the native four shapes
contains its own true old clock in the closed interval even
when one end is a synthetic cap. -/
theorem actualS1_native_small_exact_four_shapes_keep_their_original_old_clock_between_their_own_roots
    (D U : Set (SpaceModel×ℝ)) (p : SpaceModel) (a : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle D U p a) :
    a∈Icc (R.lo p) (R.hi p) := by
  constructor
  · have h := R.lower
    by_cases L : R.lowerFace=true
    · have e : R.lo p=a := by simpa [L] using h
      exact e.le
    · have e : R.lo p=a-R.ρ := congrFun (by simpa [L] using h) p
      rw [e]
      linarith only [R.ρ_pos]
  · have h := R.upper
    by_cases L : R.upperFace=true
    · have e : R.hi p=a := by simpa [L] using h
      exact e.symm.le
    · have e : R.hi p=a+R.ρ := congrFun (by simpa [L] using h) p
      rw [e]
      linarith only [R.ρ_pos]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_small_weak_rectangle_reads_the_same_positive_gaps_as_its_genuine_large_product
#print axioms EMClassification.Tod4.actualS1_native_small_exact_four_shapes_keep_their_original_old_clock_between_their_own_roots
