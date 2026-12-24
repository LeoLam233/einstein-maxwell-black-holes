import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! C30R §7.3: on the actual stationary product graph its time
function τ-u increases along each admissible physical path.
The two chosen paths bound the true height using their own time
increments, independently of how long the filled ends are. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def stationaryGraphClock (u : B → ℝ) (z : ℝ×B) : ℝ := z.1-u z.2

theorem stationaryGraphClock_true_path_derivative
    (u : B → ℝ) (γ : ℝ → ℝ×B) (v : ℝ×B) (t : ℝ)
    (hu : DifferentiableAt ℝ u (γ t).2) (hγ : HasDerivAt γ v t) :
    HasDerivAt (stationaryGraphClock u ∘ γ)
      (v.1-fderiv ℝ u (γ t).2 v.2) t := by
  let A := ContinuousLinearMap.fst ℝ ℝ B
  let S := ContinuousLinearMap.snd ℝ ℝ B
  have h : HasFDerivAt (stationaryGraphClock u) (A-(fderiv ℝ u (γ t).2).comp S) (γ t) :=
    A.hasFDerivAt.sub (hu.hasFDerivAt.comp (γ t) S.hasFDerivAt)
  exact h.comp_hasDerivAt t hγ

theorem stationaryGraphClock_rises_along_path
    (u : B → ℝ) (γ : ℝ → ℝ×B) (v : ℝ → ℝ×B)
    (a b : ℝ) (hab : a≤b)
    (hu : ∀ t ∈ Icc a b, DifferentiableAt ℝ u (γ t).2)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (v t) t)
    (hDirection : ∀ t ∈ Ioo a b, 0 ≤ (v t).1-fderiv ℝ u (γ t).2 (v t).2) :
    stationaryGraphClock u (γ a) ≤ stationaryGraphClock u (γ b) := by
  let F := stationaryGraphClock u ∘ γ
  have hD (t : ℝ) (ht : t ∈ Icc a b) :=
    stationaryGraphClock_true_path_derivative u γ (v t) t (hu t ht) (hγ t ht)
  have hC : ContinuousOn F (Icc a b) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hM : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hC
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t (Ioo_subset_Icc_self ht)).deriv]
      exact hDirection t ht
  exact hM (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in theorem stationaryGraph_twoWay_height_bound
    (u : B → ℝ) (y y₀ : B) (out back : ℝ) (hRef : u y₀=0)
    (hOut : stationaryGraphClock u (0,y₀) ≤ stationaryGraphClock u (out,y))
    (hBack : stationaryGraphClock u (0,y) ≤ stationaryGraphClock u (back,y₀)) :
    -back ≤ u y ∧ u y≤out := by
  simp only [stationaryGraphClock,hRef,sub_zero,zero_sub] at hOut hBack
  constructor <;> linarith only [hOut,hBack]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraphClock_true_path_derivative
#print axioms EMClassification.Tod4.stationaryGraphClock_rises_along_path
#print axioms EMClassification.Tod4.stationaryGraph_twoWay_height_bound