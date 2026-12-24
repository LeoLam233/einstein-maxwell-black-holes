import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_GENERATOR_EM_STRESS_MIXED
import TOD4_LIE_FROM_WRITTEN_PULLBACK_R2
import TOD6_ACTUAL_HORIZON_MAXWELL_PULLBACK_ZERO_R3

open Set Filter Function Matrix
open scoped Topology Manifold BigOperators Matrix
namespace EMClassification
noncomputable section

theorem horizon_chart_covector_proportional
    (α β : SpaceTimeModel →L[ℝ] ℝ) (t : SpaceTimeModel) (ht : β t ≠ 0)
    (h : ∀ w, β w = 0 → α w = 0) :
    ∀ w, α w = (α t / β t) * β w := by
  intro w
  have hB : β (w-(β w / β t) • t) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ht).symm
  have hA := h _ hB
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hA
  rw [hA]
  ring

theorem horizon_chartB_dotProduct (G : Cov2) (z u v : SpaceTimeModel) :
    chartB G z u v = (fun i => u i) ⬝ᵥ (G z *ᵥ (fun i => v i)) := by
  rw [chartB_eval,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, G z i j*(u i*v j)) = u i*∑ j, G z i j*v j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actual_horizon_mixed_Ricci_zero
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target) (k v t : SpaceTimeModel)
    (hT : chartB (coordTensor H.g p) z k t ≠ 0)
    (hTangent : chartB (coordTensor H.g p) z k v = 0)
    (hMax : ∀ q, chartB (coordTensor H.g p) z k q = 0 →
      chartB (coordTensor H.F p) z k q = 0) :
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci (coordTensor H.g p) z) *ᵥ fun j => v j) = 0 := by
  let G := coordTensor H.g p
  let F := coordTensor H.F p
  let K : Ix4 → ℝ := fun i => k i
  let V : Ix4 → ℝ := fun i => v i
  let c := chartB F z k t / chartB G z k t
  have hQ := horizon_chart_covector_proportional (chartB F z k) (chartB G z k) t hT hMax
  have hProp : (F z)ᵀ *ᵥ K = c • ((G z)ᵀ *ᵥ K) := by
    funext i
    have hh := hQ (eAxis i)
    rw [Tod4.chartB_argRightAxis,Tod4.chartB_argRightAxis] at hh
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm (F z _ _) (K _),mul_comm (G z _ _) (K _),K,c] using hh
  have hO : K ⬝ᵥ (G z *ᵥ V) = 0 := (horizon_chartB_dotProduct G z k v).symm.trans hTangent
  have hF : V ⬝ᵥ (F z *ᵥ K) = 0 := by
    rw [← horizon_chartB_dotProduct F z v k]
    change chartB (coordTensor H.F p) z v k = 0
    have hK := hMax v hTangent
    have hAlt (w : SpaceTimeModel) : chartB (coordTensor H.F p) z w w = 0 := by
      rw [chartB_physical]
      exact H.F_alt _ _
    have alt := hAlt (k+v)
    simp only [map_add,_root_.add_apply] at alt
    rw [hAlt k,hAlt v] at alt
    linarith only [alt,hK]
  have hZero := horizon_null_tangent_emStress_zero_of_proportional G F z K V
    (isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p hz).ne)
    c hProp hO hF
  have hEq : Matrix.of (ricci G z) = (2:ℝ) • Matrix.of (emStress G F z) := by
    ext i j
    exact (H.equations p z hz).1 i j
  change K ⬝ᵥ (Matrix.of (ricci G z) *ᵥ V) = 0
  rw [hEq,Matrix.smul_mulVec,dotProduct_smul,hZero,smul_zero]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_mixed_Ricci_zero
