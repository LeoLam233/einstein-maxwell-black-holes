import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_ORIGINAL_SIDE_SMOOTH_JET_R2
import TOD6_HORIZON_ACTUAL_CORNER_COMMON_EPIGRAPH_BUFFER_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_PHYSICAL_ONE_SIDE_LIP_HESSIAN_LAW

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Simultaneous smooth extensions of the same two height jets on
the same original positive-side epigraph. Only the actual positive
gap, in the original common spatial box, is used. -/
theorem horizon_corner_two_actual_height_jets_smooth_same_open_side
    (axis : SpaceModel) (a : SpaceModel → ℝ) (v top R C : ℝ)
    (hv : 0 < v) (hTop : 0 < top) (hC : 0 ≤ C) (ha : a 0 = 0)
    (hLip : ∀ u ∈ closedBall (0:SpaceModel) v, ∀ w ∈ closedBall (0:SpaceModel) v,
      |a u-a w| ≤ C*‖u-w‖)
    (P Q : SpaceModel → ℝ) (Kp Kq K : NNReal)
    (hP : LipschitzWith Kp P) (hQ : LipschitzWith Kq Q) (hP₀ : P 0 = 0) (hQ₀ : Q 0 = 0)
    (hLower : ∀ y ∈ closedBall (0:SpaceModel) v, a y ∈ Ioo (-top) top)
    (hSide : ∀ y ∈ closedBall (0:SpaceModel) v, ∀ t ∈ Ioo (-top) top,
      a y < t → t • axis+y ∈ ball (0:SpaceModel) R ∧ 0 < (P-Q) (t • axis+y))
    (J : OriginalCornerFirstJet → OriginalCornerHessSlot) (hJ : ContDiff ℝ ∞ J)
    (hJet : ∀ x ∈ ball (0:SpaceModel) R, 0 < (P-Q) x →
      ∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), ContDiffAt ℝ (1+1) b x ∧
        ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ K ∧ fderiv ℝ (fderiv ℝ b) x = J (x,b x,fderiv ℝ b x)) :
    let A := originalCornerVerticalAffine axis
    let W := originalWedgeEpigraph a (closedBall (0:SpaceModel) v) top
    ∃ O : Set OriginalCornerVerticalDomain, IsOpen O ∧ 0 ∈ O ∧
      ∃ p q : OriginalCornerVerticalDomain → OriginalCornerVerticalJet,
        ContDiffOn ℝ ∞ p O ∧ ContDiffOn ℝ ∞ q O ∧
        ∀ x ∈ O∩W, p x = normOriginalWedgeFirstJet (P∘A) x ∧
          q x = normOriginalWedgeFirstJet (Q∘A) x := by
  dsimp only
  let S := closedBall (0:SpaceModel) v
  let W := originalWedgeEpigraph a S top
  let A := originalCornerVerticalAffine axis
  obtain ⟨ρ,hρ,r,hr,hBuffer⟩ := horizon_corner_one_common_epigraph_buffer top C hTop hC
  have hZ : (0:SpaceModel) ∈ S := mem_closedBall_self hv.le
  have hLower' (y : SpaceModel) (hy : y ∈ S) : -top ≤ a y := (hLower y hy).1.le
  have hAll (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ)))
      (x : OriginalCornerVerticalDomain) (hx : x ∈ W) :
      ContDiffAt ℝ (1+1) b (A x) ∧ ‖fderiv ℝ (fderiv ℝ b) (A x)‖ ≤ K ∧
        fderiv ℝ (fderiv ℝ b) (A x) = J (A x,b (A x),fderiv ℝ b (A x)) := by
    obtain ⟨hxS,hxLo,hxHi⟩ := (show x.1 ∈ S ∧ a x.1 < x.2 ∧ x.2 < top from hx)
    have hT : x.2 ∈ Ioo (-top) top := ⟨(hLower x.1 hxS).1.trans hxLo,hxHi⟩
    obtain ⟨hxR,hgap⟩ := hSide x.1 hxS x.2 hT hxLo
    have hA : A x = x.2 • axis+x.1 := original_corner_vertical_affine_reads_actual_point axis x.1 x.2
    exact hJet (A x) (hA.symm ▸ hxR) (hA.symm ▸ hgap) b hb
  obtain ⟨Op,hOp,hp0,p,hp,hpR⟩ := original_corner_vertical_original_side_produces_smooth_jet axis a S
    (convex_closedBall _ _) top C ρ r hC hρ hr hBuffer hZ ha hLip hLower' P Kp K hP hP₀ J hJ
    (hAll P (by simp))
  obtain ⟨Oq,hOq,hq0,q,hq,hqR⟩ := original_corner_vertical_original_side_produces_smooth_jet axis a S
    (convex_closedBall _ _) top C ρ r hC hρ hr hBuffer hZ ha hLip hLower' Q Kq K hQ hQ₀ J hJ
    (hAll Q (by simp))
  refine ⟨Op∩Oq,hOp.inter hOq,⟨hp0,hq0⟩,p,q,hp.mono inter_subset_left,hq.mono inter_subset_right,?_⟩
  exact fun x hx => ⟨hpR x ⟨hx.1.1,hx.2⟩,hqR x ⟨hx.1.2,hx.2⟩⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_two_actual_height_jets_smooth_same_open_side
