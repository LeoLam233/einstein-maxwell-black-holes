import TOD4_S1_ACTUAL_LONGER_WORDS_SAME_SUBSEQUENCE_PRESERVES_NATIVE_AE_JETS_R3

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- For moving finite durations, subsequence length convergence
ensures clamping is literally invisible to each true native
velocity before the limiting last time. -/
theorem ClassificationInput.actualS1_same_bounded_words_before_limiting_last_time_keep_native_jets
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (d : ℕ→ℝ) (d0 : ∀ n,0≤d n) (a : ℕ→ℝ→M) (ε : ℕ→ℝ) (ep : ∀ n,0≤ε n)
    (J : ∀ n,∀ᵐ t ∂(volume : Measure ℝ),t∈Ioo (0:ℝ) (d n)→
      ActualS1WideUnitNativeJetAt H V (ε n) (a n) t)
    (φ : ℕ→ℕ) (l j : ℝ) (lim : Tendsto (d∘φ) atTop (𝓝 l)) (jl : j<l) :
    let a' := fun n s=>a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n)) s).val
    ∀ᶠ n in atTop,0≤ε (φ n) ∧ ∀ᵐ s ∂(volume : Measure ℝ),s∈Ioo (0:ℝ) j →
      ActualS1WideUnitNativeJetAt H V (ε (φ n)) (a' n) s := by
  intro a'
  filter_upwards [lim.eventually (Ioi_mem_nhds jl)] with n N
  refine ⟨ep (φ n),?_⟩
  filter_upwards [J (φ n)] with s P S
  have SN : s∈Ioo (0:ℝ) (d (φ n)) := ⟨S.1,S.2.trans N⟩
  apply actualS1_same_wide_unit_native_jet_congr_on_time_germ H V (ε (φ n)) (a (φ n)) (a' n) s ?_ (P SN)
  filter_upwards [isOpen_Ioo.mem_nhds SN] with t T
  change a (φ n) t=a (φ n) (Tod4.actualS1FiniteArcClockClamp (d (φ n)) (d0 (φ n)) t).val
  rw [Tod4.actualS1_finite_arc_clock_clamp_same_if_inside _ _ _ ⟨T.1.le,T.2.le⟩]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_bounded_words_before_limiting_last_time_keep_native_jets

