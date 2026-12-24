import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "X" => E × ℝ
local notation "J" => ℝ × (X →L[ℝ] ℝ)

/-- Smoothness is for the very physical edge height and the actual
corner time read from both physical sheets. No new graph root is
substituted for the original side-selected lip. -/
theorem horizon_corner_original_lip_IFT_same_height_and_time
    (a u : E→ℝ) (o : E) (P Q : X→J)
    (hP : ContDiffAt ℝ ∞ P (o,a o)) (hQ : ContDiffAt ℝ ∞ Q (o,a o))
    (hA : ContinuousAt a o)
    (hRead : ∀ᶠ y in 𝓝 o, (P (y,a y)).1 = u y ∧ (Q (y,a y)).1 = u y)
    (κ : ℝ) (hκ : 0 < κ)
    (hDiff : κ ≤ fderiv ℝ (fun x => (P x).1-(Q x).1) (o,a o) (0,1)) :
    ContDiffAt ℝ ∞ a o ∧ ContDiffAt ℝ ∞ u o := by
  let d := fun x : X => (P x).1-(Q x).1
  have hD : ContDiffAt ℝ ∞ d (o,a o) := hP.fst.sub hQ.fst
  have hZero : ∀ᶠ y in 𝓝 o, d (y,a y) = 0 := hRead.mono
    (fun y hy => by change (P (y,a y)).1-(Q (y,a y)).1 = 0; rw [hy.1,hy.2,sub_self])
  have hN : fderiv ℝ d (o,a o) (0,1) ≠ 0 := (hκ.trans_le hDiff).ne'
  have hSa := WedgeEdge.original_wedge_selected_edge_is_smooth_of_actual_gap d o a hD hA hZero hN
  have hU : ContDiffAt ℝ ∞ (fun y => (P (y,a y)).1) o :=
    ContDiffAt.comp (g := fun x : X => (P x).1) (f := fun y : E => (y,a y)) o hP.fst (contDiffAt_id.prodMk hSa)
  exact ⟨hSa,hU.congr_of_eventuallyEq (hRead.mono (fun _ h => h.1.symm))⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_lip_IFT_same_height_and_time
