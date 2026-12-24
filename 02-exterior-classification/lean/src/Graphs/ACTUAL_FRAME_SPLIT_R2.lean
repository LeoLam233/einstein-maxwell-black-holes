import TOD4_GRAPH_JACOBI_ACTUAL_FRAME_R6
import TOD6_HORIZON_LORENTZ_FRAME_EXPANSION

/-! Both geometry inputs to the actual maximal graph Jacobi trace
are produced by expanding in the same physical adapted frame.
Only the three actual spatial slots, not the time variation, enter
the Gauss and Weingarten decompositions. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators ContDiff
noncomputable section

def chartBLinear₂ (G : Cov2) (x : SpaceTimeModel) :
    SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ where
  toFun u := (chartB G x u).toLinearMap
  map_add' u v := by ext w; simp
  map_smul' t u := by ext w; simp

theorem actualNormalFrame_decompose
    (hDim : Module.finrank ℝ SpaceTimeModel = 4)
    (G : Cov2) (x : SpaceTimeModel) (e : Ix4 → SpaceTimeModel)
    (orth : ∀ a b, chartB G x (e a) (e b) = normDFrame a b)
    (v : SpaceTimeModel) :
    v = (-chartB G x (e 0) v) • e 0 +
      ∑ b : Ix3, (chartB G x (e b.succ) v) • e b.succ := by
  have hε (i : Ix4) : normFrameSign i*normFrameSign i=1 := by
    by_cases hi : i=0 <;> simp [normFrameSign,hi]
  have hO (a b : Ix4) :
      chartBLinear₂ G x (e a) (e b) = if a=b then normFrameSign a else 0 := by
    change chartB G x (e a) (e b) = _
    rw [orth]
    simp [normDFrame,Matrix.diagonal_apply]
  have h := horizon_lorentz_frame_expansion hDim (chartBLinear₂ G x) e normFrameSign hε hO v
  rw [Fin.sum_univ_succ] at h
  simpa [chartBLinear₂,normFrameSign] using h.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualGraphTangentialAcceleration
    (G : Cov2) (j : E → SpaceTimeModel) (x : E) (z : Ix3 → E)
    (e : Ix4 → SpaceTimeModel) (i : Ix3) : E :=
  ∑ b : Ix3, (chartB G (j x) (e b.succ) (immersionSecond G j x (z i) (z i))) • z b

theorem actualGraphGauss_decomposition_spatial
    (hDim : Module.finrank ℝ SpaceTimeModel = 4)
    (G : Cov2) (j N : E → SpaceTimeModel) (x : E) (z : Ix3 → E)
    (e : Ix4 → SpaceTimeModel) (hN : e 0 = N x)
    (hTan : ∀ i : Ix3, e i.succ = fderiv ℝ j x (z i))
    (orth : ∀ a b, chartB G (j x) (e a) (e b) = normDFrame a b) (i : Ix3) :
    let W := immersionSecond G j x (z i) (z i)
    let k := -chartB G (j x) (N x) W
    W = (fderiv ℝ j x) (actualGraphTangentialAcceleration G j x z e i) + k • N x := by
  let W := immersionSecond G j x (z i) (z i)
  let S := actualGraphTangentialAcceleration G j x z e i
  have hW := actualNormalFrame_decompose hDim G (j x) e orth W
  have hp : (fderiv ℝ j x) S = ∑ b : Ix3,(chartB G (j x) (e b.succ) W) • e b.succ := by
    unfold S actualGraphTangentialAcceleration
    simp only [map_sum,map_smul,←hTan]
    rfl
  dsimp only
  change W = (fderiv ℝ j x) S+(-chartB G (j x) (N x) W) • N x
  rw [hp,←hN]
  exact hW.trans (add_comm _ _)

theorem actualGraphWeingarten_decomposition_spatial
    (hDim : Module.finrank ℝ SpaceTimeModel = 4)
    (G : Cov2) (j N : E → SpaceTimeModel) (x : E) (z : Ix3 → E)
    (e : Ix4 → SpaceTimeModel) (M : MetricConnectionAt G (j x))
    (hj : DifferentiableAt ℝ j x) (hN : DifferentiableAt ℝ N x)
    (hUnit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)=-1)
    (hN₀ : e 0 = N x)
    (hTan : ∀ i : Ix3, e i.succ = fderiv ℝ j x (z i))
    (orth : ∀ a b, chartB G (j x) (e a) (e b) = normDFrame a b) (i : Ix3) :
    normCutPullNabla G j N x (z i) =
      ∑ b : Ix3,graphFamilySecondForm G j N (z i) (z b) x • e b.succ := by
  let W := normCutPullNabla G j N x (z i)
  have hW := actualNormalFrame_decompose hDim G (j x) e orth W
  have h0 : chartB G (j x) (e 0) W=0 := by
    rw [hN₀]
    exact norm_cut_normal_derivative_tangent G j N x (z i) M hj hN hUnit
  have hk (b : Ix3) : chartB G (j x) (e b.succ) W =
      graphFamilySecondForm G j N (z i) (z b) x := by
    rw [M.symm,hTan]
    rfl
  simpa only [h0,neg_zero,zero_smul,zero_add,hk] using hW

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNormalFrame_decompose
#print axioms EMClassification.Tod4.actualGraphGauss_decomposition_spatial
#print axioms EMClassification.Tod4.actualGraphWeingarten_decomposition_spatial