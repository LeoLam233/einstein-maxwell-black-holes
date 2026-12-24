import TOD6_HORIZON_ACTUAL_CORNER_GAP_TAYLOR_FROM_LOCAL_HESSIAN
import TOD6_HORIZON_ACTUAL_CORNER_SAME_POS_LABEL_EXACT_EDGE
import TOD6_HORIZON_ACTUAL_CORNER_UNIFORM_LOWER_BUFFER

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- With a same-label top disk and a true lower buffer, the whole
original physical upper wedge is an epigraph of one exact edge
height. No smooth extension of the height at that edge is used. -/
theorem horizon_corner_true_written_vertical_family_exact_epigraph
    (d : SpaceModel → ℝ) (dC : Continuous d) (axis : SpaceModel)
    (S : Set SpaceModel) (l h κ a₀ top : ℝ)
    (hl : l < a₀) (ha₀ : a₀ < 0) (hh : 0 < h) (hκ : 0 < κ)
    (ht : top ∈ Ioo l h)
    (hTop : ∀ y ∈ S, 0 < d (top • axis+y) ∧ 0 < fderiv ℝ d (top • axis+y) axis)
    (hSlope : ∀ y ∈ S, ∀ t ∈ Ioo l h, 0 < d (t • axis+y) →
      ContDiffAt ℝ (1+1) d (t • axis+y) ∧
        (fderiv ℝ d (t • axis+y) axis ≤ -κ ∨ κ ≤ fderiv ℝ d (t • axis+y) axis))
    (hSmall : ∀ y ∈ S, d y < κ*(-a₀)) :
    ∃ a : SpaceModel → ℝ, ∀ y ∈ S, a y ∈ Ioo l h ∧ d (a y • axis+y) = 0 ∧
      ∀ t ∈ Ioo l h,
        (0 < d (t • axis+y) ∧ 0 < fderiv ℝ d (t • axis+y) axis) ↔ a y < t := by
  let U := fun y => {t ∈ Ioo l h | 0 < d (t • axis+y) ∧ 0 < fderiv ℝ d (t • axis+y) axis}
  let a := fun y => sInf (U y)
  refine ⟨a,?_⟩
  intro y hy
  let x := fun t : ℝ => t • axis+y
  let f := d ∘ x
  let F := fun t => fderiv ℝ d (x t) axis
  let W := {t ∈ Ioo l h | 0 < f t}
  have hX (t : ℝ) : HasDerivAt x axis t := by
    simpa only [x,id_eq,one_smul] using (((hasDerivAt_id t).smul_const axis).add_const y)
  have hXC : Continuous x := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  have hW₀ (t : ℝ) (ht : t ∈ W) : t ∈ Ioo l h ∧ 0 < d (t • axis+y) := ht
  have hSlope' (t : ℝ) (ht : t ∈ W) : ContDiffAt ℝ (1+1) d (x t) :=
    (hSlope y hy t (hW₀ t ht).1 (hW₀ t ht).2).1
  have hF : ContinuousOn F W := by
    intro t ht
    have hD : ContinuousAt (fderiv ℝ d) (x t) := (hSlope' t ht).fderiv_right_succ.continuousAt
    exact ((hD.comp hXC.continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have hJet (t : ℝ) (ht : t ∈ W) : HasDerivAt f (F t) t :=
    ((hSlope' t ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hX t)
  have hGap (t : ℝ) (ht : t ∈ W) : F t ≤ -κ ∨ κ ≤ F t :=
    (hSlope y hy t (hW₀ t ht).1 (hW₀ t ht).2).2
  have hSmall' : f 0 < κ*(-a₀) := by simpa only [f,x,Function.comp_apply,zero_smul,zero_add] using hSmall y hy
  have hExact := horizon_corner_same_original_positive_label_exact_edge f F l h κ a₀ top hl ha₀ hh
    (dC.comp hXC).continuousOn W rfl hF hGap hJet hκ ⟨ht,(hTop y hy).1⟩ (hTop y hy).2 hSmall'
  have hSet : {t | t ∈ W ∧ 0 < F t} = U y := by
    ext t
    change ((t ∈ Ioo l h ∧ 0 < d (t • axis+y)) ∧ 0 < fderiv ℝ d (t • axis+y) axis)
      ↔ (t ∈ Ioo l h ∧ (0 < d (t • axis+y) ∧ 0 < fderiv ℝ d (t • axis+y) axis))
    exact and_assoc
  rw [hSet] at hExact
  have hSame : U y = Ioo (a y) h := hExact.2.1
  have haU : a y ∈ Ioo l h := hExact.1
  have haZero : d (a y • axis+y) = 0 := hExact.2.2
  refine ⟨haU,haZero,?_⟩
  intro t ht'
  constructor
  · intro hs
    have hM : t ∈ U y := ⟨ht',hs⟩
    rw [hSame] at hM
    exact hM.1
  · intro hLt
    have hM : t ∈ U y := hSame.symm ▸ (show t ∈ Ioo (a y) h from ⟨hLt,ht'.2⟩)
    exact hM.2

end
end EMClassification
#print axioms EMClassification.horizon_corner_true_written_vertical_family_exact_epigraph
