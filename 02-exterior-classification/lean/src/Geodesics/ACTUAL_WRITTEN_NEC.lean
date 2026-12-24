import DOC_ACTUAL_NULL_ENERGY_CORE_R2
import GEODESIC_ACTUAL_NORMAL_ENERGY

open Matrix
open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


theorem chartB_matrix (G : Cov2) (z u v : SpaceTimeModel) :
    (fun i => u i) ⬝ᵥ (G z *ᵥ (fun i => v i)) = chartB G z u v := by
  rw [chartB_eval]
  simp only [dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ClassificationInput.written_null_Ricci_nonnegative
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (target : z ∈ (extChartAt STModel p).target) (k : SpaceTimeModel)
    (nonzero : k ≠ 0) (null : chartB (coordTensor H.g p) z k k = 0) :
    let c : Ix4 → ℝ := fun i => k i
    0 ≤ c ⬝ᵥ (Matrix.of (ricci (coordTensor H.g p) z) *ᵥ c) := by
  let e := extChartAt STModel p
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm z) := mfderiv STModel STModel e.symm z
  have hin : Injective J := (actualWrittenInverseDerivative_bijective p z target).1
  have hn : J k ≠ 0 := fun h => nonzero (hin (h.trans J.map_zero.symm))
  let G := coordTensor H.g p
  let F := coordTensor H.F p
  let c : Ix4 → ℝ := fun i => k i
  let s : Ix4 → ℝ := (F z)ᵀ *ᵥ c
  let w : SpaceTimeModel := WithLp.toLp 2 ((G z)⁻¹ *ᵥ s)
  let a : Ix4 → ℝ := fun i => w i
  have out : (G z) *ᵥ a = s := by
    change (G z) *ᵥ ((G z)⁻¹ *ᵥ s) = s
    have hd : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
      (actualWrittenMetric_det_ne_zero H.g H.lorentz p z target)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G z) hd, Matrix.one_mulVec]
  have alt : c ⬝ᵥ s = 0 := by
    change c ⬝ᵥ ((F z)ᵀ *ᵥ c) = 0
    rw [Matrix.mulVec_transpose,dotProduct_comm c (c ᵥ* F z),← Matrix.dotProduct_mulVec]
    exact (chartB_matrix F z k k).trans ((chartB_physical H.F p z k k).trans (H.F_alt _ _))
  have orth : H.g (e.symm z) (J k) (J w) = 0 := by
    calc
      _ = c ⬝ᵥ ((G z) *ᵥ a) := ((chartB_matrix G z k w).trans (chartB_physical H.g p z k w)).symm
      _ = c ⬝ᵥ s := by rw [out]
      _ = 0 := alt
  have stress : 0 ≤ c ⬝ᵥ (Matrix.of (emStress G F z) *ᵥ c) := by
    have hzero : c ⬝ᵥ ((G z) *ᵥ c) = 0 := (chartB_matrix G z k k).trans null
    rw [emStress_shadow_on_null G F z c hzero]
    change 0 ≤ s ⬝ᵥ a
    calc
      0 ≤ H.g (e.symm z) (J w) (J w) :=
        actualLorentz_nullPerp_nonnegative H.g H.lorentz _ (J k) (J w) hn
          ((chartB_physical H.g p z k k).symm.trans null) orth
      _ = a ⬝ᵥ ((G z) *ᵥ a) := ((chartB_matrix G z w w).trans (chartB_physical H.g p z w w)).symm
      _ = s ⬝ᵥ a := by rw [out,dotProduct_comm a s]
  have phys := (H.equations p z target).1
  have ric : Matrix.of (ricci G z) = (2 : ℝ) • Matrix.of (emStress G F z) := by
    ext i j
    exact phys i j
  change 0 ≤ c ⬝ᵥ (Matrix.of (ricci G z) *ᵥ c)
  rw [ric,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_nonneg (by norm_num) stress

end EMClassification
#print axioms EMClassification.chartB_matrix
#print axioms EMClassification.ClassificationInput.written_null_Ricci_nonnegative
