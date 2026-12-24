import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_TRUE_RIGHT_INVERSE
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_PASS_TO_LIP

open Set Filter Function
open scoped ContDiff Topology
namespace EMClassification
noncomputable section

/-- The smooth continued height in genuine spatial coordinates has
the original recovered graph covector at the lip. This verifies the
first jet of the actual continued scalar, not merely a formal slot. -/
theorem horizon_corner_continued_spatial_height_same_lip_first_jet
    (e : SpaceModel) (he : ‖e‖ = 1)
    (b : SpaceModel → ℝ) (P : OriginalCornerVerticalDomain → OriginalCornerVerticalJet)
    (O : Set OriginalCornerVerticalDomain) (hO : IsOpen O)
    (hP : ContDiffOn ℝ ∞ P O)
    (W : Set SpaceModel) (hW : IsOpen W) (x : SpaceModel) (hx : x ∈ closure W)
    (hxO : originalCornerVerticalTrueRightInverse e he x ∈ O)
    (hSame : ∀ y ∈ W, DifferentiableAt ℝ b y ∧
      P (originalCornerVerticalTrueRightInverse e he y) =
        normOriginalWedgeFirstJet (b ∘ originalCornerVerticalAffine e)
          (originalCornerVerticalTrueRightInverse e he y)) :
    let R := originalCornerVerticalTrueRightInverse e he
    let bExt := fun y => (P (R y)).1
    ContDiffAt ℝ ∞ bExt x ∧
      fderiv ℝ bExt x = originalCornerVerticalSlopeRead (P (R x)).2 := by
  dsimp only
  let R := originalCornerVerticalTrueRightInverse e he
  let A := originalCornerVerticalAffine e
  let bExt := fun y => (P (R y)).1
  let D := fun y => originalCornerVerticalSlopeRead (P (R y)).2
  have hPC := (hP (R x) hxO).contDiffAt (hO.mem_nhds hxO)
  have hB : ContDiffAt ℝ ∞ bExt x := hPC.fst.comp x R.contDiff.contDiffAt
  have hC : ContinuousAt (fderiv ℝ bExt) x :=
    ((hB.of_le (by simp : (0+1:WithTop ENat) ≤ ∞)).fderiv_right_succ).continuousAt
  have hComp : Continuous (originalCornerVerticalSlopeRead) := by
    exact ((ContinuousLinearMap.compL ℝ SpaceModel OriginalCornerVerticalDomain ℝ).flip
      (ContinuousLinearMap.inl ℝ SpaceModel ℝ)).continuous
  have hD : ContinuousAt D x := hComp.continuousAt.comp (hPC.snd.continuousAt.comp R.continuous.continuousAt)
  have hR (y : SpaceModel) : A (R y) = y := original_corner_vertical_true_right_inverse_reads_same_spatial e he y
  have hh (y : SpaceModel) (hy : y ∈ W) : bExt y = b y := by
    change (P (R y)).1 = b y
    rw [(hSame y hy).2]
    change b (A (R y)) = b y
    rw [hR]
  have hEq (y : SpaceModel) (hy : y ∈ W) : fderiv ℝ bExt y = D y := by
    have heq : bExt =ᶠ[𝓝 y] b := (show ∀ᶠ t in 𝓝 y, t ∈ W from hW.mem_nhds hy).mono hh
    rw [heq.fderiv_eq]
    change fderiv ℝ b y = originalCornerVerticalSlopeRead (P (R y)).2
    rw [(hSame y hy).2]
    have hDiff : DifferentiableAt ℝ b (A (R y)) := (hR y).symm ▸ (hSame y hy).1
    rw [show (normOriginalWedgeFirstJet (b ∘ A) (R y)).2 =
      fderiv ℝ (b ∘ A) (R y) from rfl,
      original_corner_vertical_true_slope_recovery e b (R y) hDiff,hR]
  have : NeBot (𝓝[W] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hE : (fderiv ℝ bExt) =ᶠ[𝓝[W] x] D := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hEq y hy
  exact ⟨hB,tendsto_nhds_unique (hC.mono_left nhdsWithin_le_nhds)
    ((hD.mono_left nhdsWithin_le_nhds).congr' hE.symm)⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_continued_spatial_height_same_lip_first_jet
