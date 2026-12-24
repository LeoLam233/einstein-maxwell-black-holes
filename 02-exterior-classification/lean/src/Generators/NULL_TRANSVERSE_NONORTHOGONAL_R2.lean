import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_SMOOTH

open Set
open scoped ContDiff
namespace EMClassification
noncomputable section

def horizonScreenGramDet (B : ChartBilinear) (X Y : SpaceTimeModel) : ℝ :=
  B X X * B Y Y - (B X Y)^2

/-- Null conjugate to the transported radical, orthogonal to the
actual (not generally orthonormal) two coordinate derivatives of F₀. -/
def horizonGeneratorNullNonorthogonal
    (B : ChartBilinear) (k X Y t : SpaceTimeModel) : SpaceTimeModel :=
  let W := (B k t)⁻¹ • t
  let d := horizonScreenGramDet B X Y
  let p := (B Y Y * B X W - B X Y * B Y W)/d
  let q := (B X X * B Y W - B X Y * B X W)/d
  horizonGeneratorNullTransverseCorrection B k (W-p • X-q • Y)

theorem horizon_generator_null_nonorthogonal_slots
    (B : ChartBilinear) (k X Y t : SpaceTimeModel)
    (hs : ∀ a b, B a b = B b a)
    (hk : B k k = 0) (hx : B k X = 0) (hy : B k Y = 0)
    (ht : B k t ≠ 0) (hd : horizonScreenGramDet B X Y ≠ 0) :
    let N := horizonGeneratorNullNonorthogonal B k X Y t
    B k N = 1 ∧ B X N = 0 ∧ B Y N = 0 ∧ B N N = 0 := by
  let W := (B k t)⁻¹ • t
  let d := horizonScreenGramDet B X Y
  let p := (B Y Y * B X W - B X Y * B Y W)/d
  let q := (B X X * B Y W - B X Y * B X W)/d
  let n := W-p • X-q • Y
  have hW : B k W = 1 := by
    dsimp only [W]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  have hN₀ : B k n = 1 := by
    simp only [n,map_sub,map_smul,hx,hy,hW,smul_zero,sub_zero]
  have hN₁ : B X n = 0 := by
    simp only [n,map_sub,map_smul,smul_eq_mul]
    dsimp only [p,q,d]
    field_simp [hd]
    unfold horizonScreenGramDet
    ring
  have hN₂ : B Y n = 0 := by
    simp only [n,map_sub,map_smul,smul_eq_mul,hs Y X]
    dsimp only [p,q,d]
    field_simp [hd]
    unfold horizonScreenGramDet
    ring
  let c := B n n/2
  change B k (n-c • k) = 1 ∧ B X (n-c • k) = 0 ∧
    B Y (n-c • k) = 0 ∧ B (n-c • k) (n-c • k) = 0
  refine ⟨?_,?_,?_,?_⟩
  · simp only [map_sub,map_smul,smul_zero,hk,sub_zero,hN₀]
  · simp only [map_sub,map_smul,smul_zero,hs X k,hx,sub_zero,hN₁]
  · simp only [map_sub,map_smul,smul_zero,hs Y k,hy,sub_zero,hN₂]
  · simp only [map_sub,map_smul,sub_apply,smul_apply,
      smul_eq_mul,hs n k,hk,hN₀,mul_zero,mul_one,sub_zero]
    dsimp only [c]
    ring

end
end EMClassification
#print axioms EMClassification.horizon_generator_null_nonorthogonal_slots