import TOD4_GRAPH_JACOBI_CURVATURE_TRACE_R5
import TOD4_GRAPH_ACTUAL_METRIC_SPATIAL
import TOD4_GRAPH_MEAN_TRACE_DIFFERENTIATION_R2

/-! The actual graph Jacobi equation at an adapted orthonormal frame,
after contracting both true second-form and changing metric jets. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators Matrix
noncomputable section

theorem graphShape_square_trace_from_orthogonal
    (G : Cov2) (x : SpaceTimeModel) (e S : Ix3 → SpaceTimeModel)
    (K : GraphSpatialMatrix)
    (he : ∀ i j, chartB G x (e i) (e j) = if i=j then 1 else 0)
    (hS : ∀ i, S i = ∑ j : Ix3, K i j • e j)
    (hK : ∀ i j, K i j = K j i) :
    (∑ i : Ix3, chartB G x (S i) (S i)) = (K*K).trace := by
  have hh (i : Ix3) : chartB G x (S i) (S i) = ∑ j : Ix3, K i j * K i j := by
    rw [hS i]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum,he,
      mul_ite,mul_one,mul_zero]
    apply Finset.sum_congr rfl
    intro a _
    simp
  simp only [hh,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [← hK i j]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualMaximalGraphJacobi_in_cut_frame
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ)
    (x w : E) (z C : Ix3 → E) (k : Ix3 → ℝ)
    (M : MetricConnectionAt G (j x)) (near : ∀ᶠ y in 𝓝 (j x), MetricConnectionAt G y)
    (hj : ContDiffAt ℝ (1+1) j x) (hN : ContDiffAt ℝ (1+1) N x)
    (hL : ContDiffAt ℝ (1+1) L x)
    (hUnit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (hOrth : ∀ i : Ix3, ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y (z i)) = 0)
    (pairB : ∀ i : Ix3, ∀ᶠ y in 𝓝 x,
      chartB G (j y) (normCutPullNabla G j N y w) (fderiv ℝ j y (z i)) = fderiv ℝ L y (z i))
    (pairC : ∀ i : Ix3, chartB G (j x) (normCutPullNabla G j N x w)
      (fderiv ℝ j x (C i)) = fderiv ℝ L x (C i))
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y)
    (hSplit : ∀ i, immersionSecond G j x (z i) (z i) =
      (fderiv ℝ j x) (C i) + k i • N x)
    (e : Ix4 → SpaceTimeModel) (hN0 : e 0 = N x)
    (hTan : ∀ i : Ix3, e i.succ = (fderiv ℝ j x) (z i))
    (orth : ∀ a b, chartB G (j x) (e a) (e b) = normDFrame a b)
    (hKDecomp : ∀ i : Ix3, normCutPullNabla G j N x (z i) =
      ∑ b : Ix3, graphFamilySecondForm G j N (z i) (z b) x • e b.succ)
    (U : Set ℝ) (hU : IsOpen U) (h0 : (0:ℝ) ∈ U)
    (hReg : ∀ a b : Ix3, ContDiffOn ℝ ∞ (fun t =>
      graphFamilyInduced G j (z a) (z b) (normCutLine x w t)) U)
    (hInv : ∀ t ∈ U, IsUnit (Matrix.of (fun a b : Ix3 =>
      graphFamilyInduced G j (z a) (z b) (normCutLine x w t))).det)
    (hMax : ∀ᶠ t : ℝ in 𝓝 0,
      graphMeanTrace
        (fun t => Matrix.of (fun a b : Ix3 => graphFamilyInduced G j (z a) (z b) (normCutLine x w t)))
        (fun t => Matrix.of (fun a b : Ix3 => graphFamilySecondForm G j N (z a) (z b) (normCutLine x w t))) t = 0) :
    (∑ i : Ix3, graphFamilyNormalHessian L x (z i) (z i) (C i)) =
      L x * ((∑ i : Ix3, chartB G (j x) (normCutPullNabla G j N x (z i))
        (normCutPullNabla G j N x (z i))) + normActualHamiltonianRicci G (j x) e 0 0) := by
  let r := normCutLine x w
  let h : ℝ → GraphSpatialMatrix := fun t =>
    Matrix.of (fun a b : Ix3 => graphFamilyInduced G j (z a) (z b) (r t))
  let K : ℝ → GraphSpatialMatrix := fun t =>
    Matrix.of (fun a b : Ix3 => graphFamilySecondForm G j N (z a) (z b) (r t))
  let dK : GraphSpatialMatrix := Matrix.of (fun a b : Ix3 =>
    fderiv ℝ (graphFamilySecondForm G j N (z a) (z b)) x w)
  let lap := ∑ i : Ix3, graphFamilyNormalHessian L x (z i) (z i) (C i)
  let R := normActualHamiltonianRicci G (j x) e 0 0
  have r0 : r 0 = x := by simp [r,normCutLine]
  have hz (a b : Ix3) :
      chartB G (j x) (e a.succ) (e b.succ) = if a=b then 1 else 0 := by
    rw [orth]
    by_cases hab : a=b
    · subst b
      simp [normDFrame,normFrameSign]
    · have hne : a.succ≠b.succ := fun h => hab (Fin.succ_inj.mp h)
      simp [normDFrame,hne,hab]
  have hI : h 0 = 1 := by
    ext a b
    simp only [h,Matrix.of_apply,r0,graphFamilyInduced,←hTan,Matrix.one_apply,hz]
  have hiInv : (1 : GraphSpatialMatrix)⁻¹ = 1 := by
    have h := Matrix.nonsing_inv_mul (1 : GraphSpatialMatrix) (by simp)
    rwa [mul_one] at h
  have hKsym (a b : Ix3) : K 0 a b = K 0 b a := by
    simpa only [K,Matrix.of_apply,r0] using
      graphFamilySecondForm_symmetric_spatial_slots G j N x (z a) (z b) M hj
        (hN.differentiableAt (by decide)) (hOrth a) (hOrth b)
  have hKsh : (∑ i : Ix3, chartB G (j x) (normCutPullNabla G j N x (z i))
      (normCutPullNabla G j N x (z i))) = (K 0*K 0).trace := by
    refine graphShape_square_trace_from_orthogonal G (j x) (fun i => e i.succ)
      (fun i => normCutPullNabla G j N x (z i)) (K 0) hz ?_ hKsym
    intro i
    simpa only [K,Matrix.of_apply,r0] using hKDecomp i
  have hJh (u : E) : DifferentiableAt ℝ (fun y => fderiv ℝ j y u) x :=
    ((hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)).clm_apply (differentiableAt_const u)
  have hG : DifferentiableAt ℝ (chartB G ∘ j) x :=
    (M.B.differentiableAt (by decide)).comp x (hj.differentiableAt (by decide))
  have dh₀ (a b : Ix3) : DifferentiableAt ℝ (graphFamilyInduced G j (z a) (z b)) x :=
    (hG.clm_apply (hJh (z a))).clm_apply (hJh (z b))
  have dh (a b : Ix3) : HasDerivAt (fun t => h t a b) (2*L x*K 0 a b) 0 := by
    have hR := norm_cut_line_derivative _ (A:=w) (dh₀ a b)
    rw [graphFamilyInduced_normal_spatial_variation G j N L x w (z a) (z b) M hj
      (hN.differentiableAt (by decide)) (hL.differentiableAt (by decide)) hNormFlow (hOrth a) (hOrth b)] at hR
    simpa only [h,K,Matrix.of_apply,r0,Function.comp_def] using hR
  have dk (a b : Ix3) : HasDerivAt (fun t => K t a b) (dK a b) 0 := by
    have hD : DifferentiableAt ℝ (graphFamilySecondForm G j N (z a) (z b)) x :=
      (hG.clm_apply (graphFamilyPullNabla_differentiable G j N x (z a) M hj hN)).clm_apply (hJh (z b))
    exact norm_cut_line_derivative _ (A:=w) hD
  have hTr : ((h 0)⁻¹*dK).trace = lap + L x * ((((h 0)⁻¹*K 0)*((h 0)⁻¹*K 0)).trace-R) := by
    have hc := graphFamilyNormalJacobi_trace_of_actual_frame G j N L x w z C k M near
      hj hN hL hUnit pairB pairC hNormFlow hSplit e hN0 hTan orth
    rw [hKsh] at hc
    simp only [hI,hiInv,one_mul,Matrix.trace,Matrix.diag,Matrix.of_apply,dK]
    unfold lap R
    rw [hc]
    simp only [Matrix.trace,Matrix.diag]
    ring
  have h := graphTrace_jacobi_contraction h K U hU 0 (L x) lap R h0 hReg hInv dK dh dk hTr hMax
  change lap = L x*(_+R)
  simpa only [hI,hiInv,one_mul,←hKsh] using h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphShape_square_trace_from_orthogonal
#print axioms EMClassification.Tod4.actualMaximalGraphJacobi_in_cut_frame
