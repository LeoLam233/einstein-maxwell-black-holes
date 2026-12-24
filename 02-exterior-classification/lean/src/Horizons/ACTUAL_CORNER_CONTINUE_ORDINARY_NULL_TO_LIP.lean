import TOD6_HORIZON_ACTUAL_CORNER_NULL_COVECTOR_SQUARE_CONTINUOUS_R4
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE
import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_FIRST_JET_BASE_R4
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_PASS_TO_LIP

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The limit of one exact written original null covector is null
in the original physical metric at the actual limit footpoint:
pull the continued first jet back through the fixed physical axis
change and center the metric at the continued original height. -/
theorem horizon_corner_continue_actual_ordinary_null_to_lip
    (G : Cov2) (z : SpaceTimeModel)
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (axis : SpaceModel) (b : SpaceModel → ℝ)
    (S : Set OriginalCornerVerticalDomain) (x : OriginalCornerVerticalDomain) (hx : x ∈ closure S)
    (P : OriginalCornerVerticalDomain → OriginalCornerVerticalJet) (hP : ContinuousAt P x)
    (hActual : ∀ y ∈ S, DifferentiableAt ℝ b (originalCornerVerticalAffine axis y) ∧
      P y = normOriginalWedgeFirstJet (b ∘ originalCornerVerticalAffine axis) y)
    (hNull : ∀ y ∈ S,
      let w := z+L (b (originalCornerVerticalAffine axis y),originalCornerVerticalAffine axis y)
      let k := chartGradient G (normWedgeConormal L b (originalCornerVerticalAffine axis y)) w
      chartB G w k k = 0)
    (hDet : ∀ y ∈ S,
      IsUnit (G (z+L (b (originalCornerVerticalAffine axis y),originalCornerVerticalAffine axis y))).det)
    (hGJet : ∀ i j, ContDiffAt ℝ 1 (fun w => G w i j)
      (z+L ((P x).1,originalCornerVerticalAffine axis x)))
    (hGDet : IsUnit (G (z+L ((P x).1,originalCornerVerticalAffine axis x))).det) :
    let w := z+L ((P x).1,originalCornerVerticalAffine axis x)
    let q := originalCornerAmbientConormal L (originalCornerVerticalSlopeRead (P x).2)
    let k := chartGradient G q w
    chartB G w k k = 0 := by
  dsimp only
  let A := originalCornerVerticalAffine axis
  let Z := fun y => z+L ((P y).1,A y)
  let q := fun y => originalCornerAmbientConormal L (originalCornerVerticalSlopeRead (P y).2)
  let B := fun y => (q y) (chartGradient G (q y) (Z y))
  have hZ : ContinuousAt Z x := continuousAt_const.add
    (L.continuous.continuousAt.comp (hP.fst.prodMk A.continuous.continuousAt))
  have hS : Continuous (originalCornerVerticalSlopeRead) := by
    exact ((ContinuousLinearMap.compL ℝ SpaceModel OriginalCornerVerticalDomain ℝ).flip
      (ContinuousLinearMap.inl ℝ SpaceModel ℝ)).continuous
  have hq : ContinuousAt q x := (original_corner_ambient_conormal_as_continuous_affine L).continuousAt.comp
    (hS.continuousAt.comp hP.snd)
  have hB : ContinuousAt B x :=
    (horizon_corner_actual_null_covector_square_continuous G (Z x) (q x) hGJet
      ((isUnit_iff_ne_zero).mp hGDet)).tendsto.comp (hZ.prodMk hq).tendsto
  have hReads (y : OriginalCornerVerticalDomain) (hy : y ∈ S) :
      Z y = z+L (b (A y),A y) ∧ ⇑(q y) = normWedgeConormal L b (A y) := by
    obtain ⟨hyD,hyP⟩ := hActual y hy
    have hQR : originalCornerVerticalSlopeRead (P y).2 = fderiv ℝ b (A y) := by
      rw [hyP]
      exact original_corner_vertical_true_slope_recovery axis b y hyD
    constructor
    · change z+L ((P y).1,A y) = _
      rw [hyP]
      rfl
    · change ⇑(originalCornerAmbientConormal L (originalCornerVerticalSlopeRead (P y).2)) = _
      rw [hQR]
      rfl
  have hZero (y : OriginalCornerVerticalDomain) (hy : y ∈ S) : B y = 0 := by
    have hPair := chartGradient_pair G (q y) (Z y) (chartGradient G (q y) (Z y))
      (by rw [(hReads y hy).1]; exact hDet y hy)
    rw [(q y).hasFDerivAt.fderiv] at hPair
    have hNull' := hNull y hy
    change q y (chartGradient G (q y) (Z y)) = 0
    rw [←hPair,(hReads y hy).1,(hReads y hy).2]
    exact hNull'
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hE : B =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hZero y hy
  have hClose : B x = 0 := tendsto_nhds_unique (hB.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hE.symm)
  have hPair := chartGradient_pair G (q x) (Z x) (chartGradient G (q x) (Z x)) hGDet
  rw [(q x).hasFDerivAt.fderiv] at hPair
  exact hPair.trans hClose

end
end EMClassification
#print axioms EMClassification.horizon_corner_continue_actual_ordinary_null_to_lip
