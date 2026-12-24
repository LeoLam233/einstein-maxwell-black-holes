import TOD6_HORIZON_ACTUAL_CORNER_EPIGRAPH_JET_LIMIT_RECEIPTS_R2
import TOD2_WEDGE_TRUE_ONE_SIDE_JET_HAS_LOCAL_SMOOTH_EXTENSION_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "X" => E × ℝ
local notation "J" => ℝ × (X →L[ℝ] ℝ)
local notation "V" => X × X × J

/-- Same physical first-jet Hessian ODE meets the genuinely
buffered epigraph at its central original lip. Its smooth
extension is the upstream input to the true spacelike corner IFT. -/
theorem horizon_corner_actual_epigraph_lip_same_jet_smooth
    [ProperSpace J] [ProperSpace V] [CompleteSpace V]
    (a : E→ℝ) (S : Set E) (hS : Convex ℝ S) (top C K ρ b : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : 0 < ρ) (hb : 0 < b)
    (hBuffer : b+2*C*ρ < top) (hZ : 0∈S) (ha₀ : a 0 = 0)
    (hLipEdge : ∀ u∈S, ∀ v∈S, |a u-a v| ≤ C*‖u-v‖)
    (f : X → ℝ) (Kf : NNReal) (hf : LipschitzWith Kf f)
    (hReg : ∀ z∈originalWedgeEpigraph a S top,
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (fderiv ℝ f) z)
    (hH : ∀ z∈originalWedgeEpigraph a S top, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K)
    (E₀ : ℝ) (hBound : ∀ z ∈ originalWedgeEpigraph a S top,
      ‖z.1‖ < ρ → z.2 < b → ‖normOriginalWedgeFirstJet f z‖ ≤ E₀)
    (F : X × J → X →L[ℝ] X →L[ℝ] ℝ) (hF : ContDiff ℝ ∞ F)
    (hSame : ∀ x ∈ originalWedgeEpigraph a S top, fderiv ℝ (fderiv ℝ f) x = F (x,normOriginalWedgeFirstJet f x)) :
    ∃ U : Set X, IsOpen U ∧ (0:X) ∈ U ∧ ∃ ext : X → J,
      ContDiffOn ℝ ∞ ext U ∧ ∀ x ∈ U ∩ originalWedgeEpigraph a S top,
        ext x = normOriginalWedgeFirstJet f x := by
  obtain ⟨j,hRay,hJet⟩ := horizon_corner_original_buffered_epigraph_jet_lim_receipts
    a S hS top C K ρ b hC hK hρ hb hBuffer hZ ha₀ hLipEdge f Kf hf
    (fun x hx => (hReg x hx).2) hH E₀ hBound
  have hTop : 0 < top := hb.trans_le (le_of_lt (lt_of_le_of_lt
    (by nlinarith only [mul_nonneg hC hρ.le] : b ≤ b+2*C*ρ) hBuffer))
  refine norm_actual_wedge_true_side_first_jet_smooth_extension a S hS top C hLipEdge
        (0:X) j ha₀.symm hZ hTop f F hF hReg hSame ?_ ?_
  · change Tendsto (fun t : ℝ => normOriginalWedgeFirstJet f (0,0+t)) (𝓝[>] (0:ℝ)) (𝓝 j)
    simpa only [zero_add] using hRay
  · intro r hr
    obtain ⟨l,hl,h⟩ := hJet r hr
    exact ⟨l,hl,fun x hx hx' => h x hx (by rwa [sub_zero] at hx')⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_actual_epigraph_lip_same_jet_smooth
