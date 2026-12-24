import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3
import TOD4_TOD5_S1_ACTUAL_THE_FINITE_LARGE_EXACT_RECTANGLES_PAY_ONE_UNIFORM_RECENTERED_SHORT_INTERVAL_AND_ITS_SAME_ROOT_ANCHOR_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1450000 in
/-- The explicit time-first form of the same exact rectangle. -/
def actualS1LargeClockOfExactNativeRectangle
    {X : Type*} [TopologicalSpace X] (D : Set X) (τ : X → ℝ)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X) (a : ℝ) (p : SpaceModel)
    (clock : ∀ z ∈ F.source,τ (F z)=z.1)
    (R : ActualS1ExactVisibleNativeRectangle
      ((fun q : SpaceModel×ℝ => F (q.2,q.1)) ⁻¹' D)
      ((Prod.swap : SpaceModel×ℝ → ℝ×SpaceModel) ⁻¹' F.source) p a) :
    ActualS1LargeExactClockRectangle (Y:=SpaceModel) D τ := by
  let d := R.ρ/2
  have d0 : 0 < d := half_pos R.ρ_pos
  have V (t : ℝ) (T : t ∈ Ioo (a-2*d) (a+2*d)) :
      t ∈ Ioo (a-R.ρ) (a+R.ρ) := by
    have h : 2*d=R.ρ := by dsimp [d]; ring
    rwa [h] at T
  let O : Set SpaceModel := ball p R.r
  have source : Ioo (a-2*d) (a+2*d) ×ˢ O ⊆ F.source := by
    intro q Q
    have P : (q.2,q.1)∈ball p R.r×ˢIoo (a-R.ρ) (a+R.ρ) :=
      ⟨Q.2,V q.1 Q.1⟩
    exact R.buffer P
  have ordered (t : ℝ) (T : t∈Ioo (a-2*d) (a+2*d)) (y : SpaceModel) (Y : y∈O) :
      F (t,y)∈D ↔ R.lo y<t∧t<R.hi y := R.exact_side y Y t (V t T)
  exact ⟨F,a,d,d0,O,isOpen_ball,source,clock,R.lo,R.hi,
    R.lo_smooth.continuousOn,R.hi_smooth.continuousOn,ordered⟩

set_option maxHeartbeats 3600000 in
theorem actualS1_one_genuine_four_shape_physical_product_produces_one_own_large_exact_clock_rectangle_preserving_simple_edge
    {X : Type*} [TopologicalSpace X] (D : Set X) (τ : X → ℝ)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X) (a : ℝ) (p : SpaceModel)
    (C : (a,p) ∈ F.source) (clock : ∀ z ∈ F.source,τ (F z)=z.1)
    (shape : ActualS1ExactVisibleNativeProductForm
      ((fun q : SpaceModel×ℝ => F (q.2,q.1)) ⁻¹' D) p a) :
    ∃ R : ActualS1LargeExactClockRectangle (Y:=SpaceModel) D τ,
      R.F = F ∧ R.a = a ∧ p ∈ R.V ∧
      F (a,p) ∈ R.F '' (Ioo (R.a-R.d) (R.a+R.d) ×ˢ R.V) ∧
      ContDiffOn ℝ ∞ R.lo R.V ∧ ContDiffOn ℝ ∞ R.hi R.V ∧
      ∀ y ∈ R.V, R.lo y=R.hi y → fderiv ℝ (R.hi-R.lo) y≠0 := by
  let σ : SpaceModel×ℝ → ℝ×SpaceModel := Prod.swap
  have S : ContinuousAt σ (p,a) := continuous_swap.continuousAt
  have NB : σ ⁻¹' F.source ∈ 𝓝 (p,a) := S.tendsto (F.open_source.mem_nhds C)
  obtain ⟨R⟩ := shape.small_exact_native_rectangle (σ ⁻¹' F.source) NB
  let G := actualS1LargeClockOfExactNativeRectangle D τ F a p clock R
  have P : p∈ball p R.r := mem_ball_self R.r_pos
  have q : 0<R.ρ/2 := half_pos R.ρ_pos
  have A : F (a,p) ∈ G.F '' (Ioo (G.a-G.d) (G.a+G.d)×ˢG.V) :=
    ⟨(a,p),⟨⟨by change a-R.ρ/2<a; linarith only [q],by change a<a+R.ρ/2; linarith only [q]⟩,P⟩,rfl⟩
  have reg (y : SpaceModel) (Y : y∈ball p R.r) (Eq : R.lo y=R.hi y) :
      fderiv ℝ (R.hi-R.lo) y≠0 := by
    rcases R.natural with O|O
    · exact False.elim ((O y Y).ne Eq)
    · exact (O.2.2 y Y).2.2
  exact ⟨G,rfl,rfl,P,A,R.lo_smooth,R.hi_smooth,reg⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1LargeClockOfExactNativeRectangle
#print axioms EMClassification.Tod4.actualS1_one_genuine_four_shape_physical_product_produces_one_own_large_exact_clock_rectangle_preserving_simple_edge
