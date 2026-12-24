import TOD4_TOD5_S1_ACTUAL_ONE_SIDED_WEAK_HEIGHT_HAS_A_BOUNDED_REAL_EXTENSION_WITH_UNCHANGED_INWARD_CONORMAL_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

/-- If the translated sample set fits in the genuine screen on an
open room, clipping the extension did not even change the mollifier
germ. This allows using the existing moved-cone inequality directly
with the a.e. derivatives of the actual original local weak height. -/
theorem actualS1_the_inward_mollifier_germ_is_independent_of_every_offscreen_extension
    (u U κ : SpaceModel→ℝ) (k : Ix3) (ε : ℝ) (s : Set SpaceModel)
    (E : EqOn U u s) (x : SpaceModel)
    (samples : ∀ᶠ q in 𝓝 x,∀ y,κ y≠0 → actualS1InwardCenter k ε q-y∈s) :
    actualS1InwardMollifiedHeight U κ k ε =ᶠ[𝓝 x] actualS1InwardMollifiedHeight u κ k ε := by
  filter_upwards [samples] with q Q
  unfold actualS1InwardMollifiedHeight
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases Y : κ y=0
  · simp only [Y,zero_mul]
  · change κ y*U (actualS1InwardCenter k ε q-y)=κ y*u (actualS1InwardCenter k ε q-y)
    rw [E (Q y Y)]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_inward_mollifier_germ_is_independent_of_every_offscreen_extension
