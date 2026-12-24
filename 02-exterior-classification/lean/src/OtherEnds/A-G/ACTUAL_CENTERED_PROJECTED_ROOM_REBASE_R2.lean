import TOD6_OTHER_END_ACTUAL_FIXED_DISK_ROOMS_ACROSS_RADIAL_CUTOFF
open Set Function Metric Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Translate the zero-centered projected root section to its literal
original projected coordinate. The two Lipschitz prices do not change
under this translation. -/
theorem other_end_actual_centered_projected_room_rebases_without_price
    {X : Type*} [TopologicalSpace X] (π : X → LabelPlane)
    (G : X → SpaceModel) (f : X → ℝ) (q : X) (K U : Set X)
    (r L C : ℝ) (hr : 0 < r)
    (A : LabelPlane → X) (hA : ContinuousOn A (ball 0 r))
    (hRead : ∀ y ∈ ball 0 r, π (A y) = π q + y)
    (hBack : ∀ l ∈ U ∩ K, π l - π q ∈ ball 0 r → A (π l-π q) = l)
    (hSizes : ∀ y z, y ∈ ball 0 r → z ∈ ball 0 r →
      dist (G (A y)) (G (A z)) ≤ L * dist y z ∧
      dist (f (A y)) (f (A z)) ≤ C * dist y z)
    (hInside : Prop)
    (hInterior : hInside → ∃ r₀ > 0, r₀ ≤ r ∧ MapsTo A (ball 0 r₀) K) :
    ∃ V : Set LabelPlane, IsOpen V ∧ π q ∈ V ∧
      ∃ A' : LabelPlane → X, ContinuousOn A' V ∧
      (∀ y ∈ V, π (A' y) = y) ∧
      (∀ l ∈ U ∩ K, π l ∈ V → A' (π l) = l) ∧
      (∀ y z, y ∈ V → z ∈ V →
        dist (G (A' y)) (G (A' z)) ≤ L * dist y z ∧
        dist (f (A' y)) (f (A' z)) ≤ C * dist y z) ∧
      (hInside →
        ∃ V₀ : Set LabelPlane, IsOpen V₀ ∧ π q ∈ V₀ ∧ V₀ ⊆ V ∧ MapsTo A' V₀ K) := by
  let V := ball (π q) r
  let T := fun y : LabelPlane => y - π q
  let A' := A ∘ T
  have hTrans (ρ : ℝ) : MapsTo T (ball (π q) ρ) (ball 0 ρ) := by
    intro y hy
    simpa only [mem_ball,dist_eq_norm,T,sub_zero] using hy
  have hIsom (y z : LabelPlane) : dist (T y) (T z) = dist y z := by
    exact dist_sub_right y z (π q)
  refine ⟨V,isOpen_ball,mem_ball_self hr,A',
    hA.comp (continuous_id.sub continuous_const).continuousOn (hTrans r),?_,?_,?_,?_⟩
  · intro y hy
    change π (A (T y)) = y
    rw [hRead (T y) (hTrans r hy)]
    dsimp only [T]
    abel
  · intro l hl hy
    exact hBack l hl (hTrans r hy)
  · intro y z hy hz
    simpa only [A',Function.comp_apply,hIsom] using hSizes (T y) (T z) (hTrans r hy) (hTrans r hz)
  · intro h
    obtain ⟨r₀,hr₀,hle,hMap⟩ := hInterior h
    exact ⟨ball (π q) r₀,isOpen_ball,mem_ball_self hr₀,ball_subset_ball hle,hMap.comp (hTrans r₀)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_centered_projected_room_rebases_without_price
