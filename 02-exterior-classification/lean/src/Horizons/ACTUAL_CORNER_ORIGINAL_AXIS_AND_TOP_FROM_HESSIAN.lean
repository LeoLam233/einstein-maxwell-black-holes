import TOD6_HORIZON_ACTUAL_CORNER_SIGNS_FROM_ACTUAL_HESSIAN
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ARBITRARILY_SMALL_TOP_DISKS

open Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- The genuine two-height Hessian estimates produce one signed
axis and arbitrarily small common top disks on the same original
label, with the sign dichotomy on the entire local gap. -/
theorem horizon_corner_same_gap_original_axis_and_top_disks
    (p q : SpaceModel → ℝ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (M K L : NNReal) (hp : LipschitzWith K p) (hq : LipschitzWith L q)
    (h₀ : (p-q) 0 = 0)
    (hW : (0:SpaceModel) ∈ closure (ball 0 R ∩ {x | 0 < (p-q) x}))
    (hSmooth : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ContDiffAt ℝ (1+1) p y ∧ ContDiffAt ℝ (1+1) q y)
    (hH : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ (p-q)) y‖ ≤ C*((p-q) y+‖fderiv ℝ (p-q) y‖))
    (hBound : ∀ y ∈ ball (0:SpaceModel) R, 0 < (p-q) y →
      ‖fderiv ℝ (fderiv ℝ p) y‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ M) :
    ∃ axis : SpaceModel, ‖axis‖ = 1 ∧ ∃ κ > (0:ℝ), ∃ r > (0:ℝ), r ≤ R ∧
      (∀ x ∈ ball (0:SpaceModel) r, 0 < (p-q) x →
        fderiv ℝ (p-q) x axis ≤ -κ ∨ κ ≤ fderiv ℝ (p-q) x axis) ∧
      ∃ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ a ∈ Ioo 0 ε, ∀ y : SpaceModel, ‖y‖ ≤ η*a →
        0 < (p-q) (a • axis+y) ∧ κ ≤ fderiv ℝ (p-q) (a • axis+y) axis := by
  obtain ⟨r,hr,hRR,A,hA,e,he,hPos,κ,hκ,hGerm⟩ :=
    horizon_corner_original_uniform_signed_labels_from_actual_hessian p q R C hR hC M K L hp hq h₀ hW hSmooth hH hBound
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hGerm
  let r₀ := min r δ
  have hr₀ : 0 < r₀ := lt_min hr hδ
  have hrR : r₀ ≤ R := (min_le_left ..).trans hRR
  have hSign (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) r₀) (hpos : 0 < (p-q) x) :
        fderiv ℝ (p-q) x e ≤ -κ ∨ κ ≤ fderiv ℝ (p-q) x e :=
    hBall (ball_subset_ball (min_le_right ..) hx) ⟨ball_subset_ball (min_le_left ..) hx,hpos⟩
  obtain ⟨s,hs,hs₀,hsA⟩ := hA
  have hD : ∀ j : ℕ, fderiv ℝ (p-q) (s j) = fderiv ℝ p (s j)-fderiv ℝ q (s j) := by
    intro j
    obtain ⟨h1,h2⟩ := hSmooth (s j) (ball_subset_ball hRR (hs j).1) (hs j).2
    exact ((h1.differentiableAt (by decide)).hasFDerivAt.sub
      (h2.differentiableAt (by decide)).hasFDerivAt).fderiv
  let P := A.1-A.2
  have hSA : Tendsto (fun j : ℕ => (fderiv ℝ p (s j),fderiv ℝ q (s j))) atTop (𝓝 A) := hsA
  have hPi : Tendsto (fun j => fderiv ℝ (p-q) (s j)) atTop (𝓝 P) := by
    have hP : Tendsto (fun j => fderiv ℝ p (s j)) atTop (𝓝 A.1) :=
      continuous_fst.continuousAt.tendsto.comp hSA
    have hQ : Tendsto (fun j => fderiv ℝ q (s j)) atTop (𝓝 A.2) :=
      continuous_snd.continuousAt.tendsto.comp hSA
    exact (hP.sub hQ).congr (fun j => (hD j).symm)
  have hDdiff (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) r₀) (hpos : 0 < (p-q) x) :
      ContDiffAt ℝ (1+1) (p-q) x :=
    let h := hSmooth x (ball_subset_ball hrR hx) hpos
    h.1.sub h.2
  refine ⟨e,he,κ,hκ,r₀,hr₀,hrR,hSign,?_⟩
  exact horizon_corner_original_common_top_disks_arbitrarily_small (p-q)
    (hp.continuous.sub hq.continuous) h₀ s hs₀ (fun j => (hs j).2) P hPi e he hPos r₀ C κ hr₀ hC hκ
    hDdiff (fun y hy => hH y (ball_subset_ball hrR hy)) hSign

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_gap_original_axis_and_top_disks
