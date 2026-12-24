import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Once the actual one-form has a primitive, its invariance along the
same complete physical flow follows directly from alternation. The
statement allows the original real Maxwell field and the actual dual
with the same generator and exterior. -/
namespace EMClassification.Tod4
open Set Function Filter
open scoped Manifold Topology
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem originalPrimitive_stationary
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M)
    (hB : IsAlternating B)
    (D : Set M) (hD : ∀ t : ℝ, MapsTo (H.flow.eval t) D D)
    (f : M → ℝ) (hf : ∀ x ∈ D, HasMFDerivAt STModel RModel f x (B x (H.T x)))
    (x : M) (hx : x ∈ D) (t : ℝ) :
    f (H.flow.eval t x) = f x := by
  let c : ℝ → M := fun s => H.flow.eval s x
  let p : ℝ → ℝ := f ∘ c
  obtain ⟨hc,hT⟩ := H.complete_generator x
  have hcD (s : ℝ) : c s ∈ D := hD s hx
  have hd (s : ℝ) : HasDerivAt p 0 s := by
    have hc' : MDifferentiableAt RModel STModel c s := hc.contMDiffAt.mdifferentiableAt (by simp)
    let L : ℝ →L[ℝ] ℝ :=
      (B (c s) (H.T (c s))).comp (mfderiv RModel STModel c s)
    have hd' : HasFDerivAt p L s :=
      ((hf (c s) (hcD s)).comp s hc'.hasMFDerivAt).hasFDerivAt
    have h : HasDerivAt p (L 1) s := hd'.hasDerivAt
    change HasDerivAt p (B (c s) (H.T (c s)) (velocity c s)) s at h
    rwa [hT s, hB (c s) (H.T (c s))] at h
  have hzero (s : ℝ) : fderiv ℝ p s = 0 := by
    simpa using (hd s).hasFDerivAt.fderiv
  have hbound (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      ‖fderiv ℝ p s - (0 : ℝ →L[ℝ] ℝ)‖ ≤ 0 := by rw [hzero s, sub_zero, norm_zero]
  have hconv : Convex ℝ (univ : Set ℝ) := convex_univ
  have hq := hconv.norm_image_sub_le_of_norm_fderiv_le'
    (fun s _ => (hd s).differentiableAt) hbound (mem_univ (0 : ℝ)) (mem_univ t)
  have hn : ‖p t - p 0‖ ≤ 0 := by simpa using hq
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  change f (H.flow.eval t x) = f (H.flow.eval 0 x) at he
  rwa [H.flow.zero] at he

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalPrimitive_stationary
