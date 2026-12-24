import DOC_ACTUAL_CHART_CENTER_TENSOR_R3
import STATIONARY_FUTURE_CORE_R2

open Set
open scoped Manifold BigOperators
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actualLorentz_causalPerp_nonnegative (g : MetricField M) (signature : LorentzSignature g)
    (x : M) (k v : TVec x) (nonzero : k ≠ 0) (causal : g x k k ≤ 0) (perp : g x k v = 0) :
    0 ≤ g x v v := by
  obtain ⟨A,equation⟩ := signature x
  have row (a b : TVec x) : g x a b = -(A a 0 * A b 0) +
      (A a 1 * A b 1 + A a 2 * A b 2 + A a 3 * A b 3) := by
    rw [equation]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have h₁ : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have h₂ : (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) := rfl
    have h₃ : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
    rw [h₁,h₂,h₃]
    ring
  have ksq : (A k 1)^2 + (A k 2)^2 + (A k 3)^2 ≤ (A k 0)^2 := by
    rw [row] at causal
    nlinarith only [causal]
  have xy : A k 1 * A v 1 + A k 2 * A v 2 + A k 3 * A v 3 = A k 0 * A v 0 := by
    rw [row] at perp
    linarith only [perp]
  have ktime : A k 0 ≠ 0 := by
    intro hk
    rw [hk] at ksq
    have z₁ : A k 1 = 0 := by nlinarith only [ksq,sq_nonneg (A k 2),sq_nonneg (A k 3)]
    have z₂ : A k 2 = 0 := by nlinarith only [ksq,sq_nonneg (A k 1),sq_nonneg (A k 3)]
    have z₃ : A k 3 = 0 := by nlinarith only [ksq,sq_nonneg (A k 1),sq_nonneg (A k 2)]
    have zero : A k = 0 := by
      ext i
      change A k i = 0
      fin_cases i <;> assumption
    exact nonzero (A.injective (zero.trans A.map_zero.symm))
  have cs : (A k 1 * A v 1 + A k 2 * A v 2 + A k 3 * A v 3)^2 ≤
      ((A k 1)^2 + (A k 2)^2 + (A k 3)^2)*((A v 1)^2 + (A v 2)^2 + (A v 3)^2) := by
    nlinarith only [sq_nonneg (A k 1 * A v 2 - A k 2 * A v 1),
      sq_nonneg (A k 1 * A v 3 - A k 3 * A v 1),sq_nonneg (A k 2 * A v 3 - A k 3 * A v 2)]
  rw [xy,mul_pow] at cs
  have sp : 0 ≤ (A v 1)^2 + (A v 2)^2 + (A v 3)^2 := by positivity
  have pay := cs.trans (mul_le_mul_of_nonneg_right ksq sp)
  have price : (A v 0)^2 ≤ (A v 1)^2 + (A v 2)^2 + (A v 3)^2 := by
    by_contra! wrong
    exact (not_lt_of_ge pay) (mul_lt_mul_of_pos_left wrong (sq_pos_of_ne_zero ktime))
  rw [row]
  nlinarith only [price]

theorem actualLorentz_nullPerp_nonnegative (g : MetricField M) (signature : LorentzSignature g)
    (x : M) (k v : TVec x) (nonzero : k ≠ 0) (null : g x k k = 0) (perp : g x k v = 0) :
    0 ≤ g x v v :=
  actualLorentz_causalPerp_nonnegative g signature x k v nonzero null.le perp

end EMClassification

#print axioms EMClassification.actualLorentz_causalPerp_nonnegative
#print axioms EMClassification.actualLorentz_nullPerp_nonnegative

open scoped Manifold BigOperators Matrix
namespace EMClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actualLorentz_no_right_kernel (g : MetricField M) (signature : LorentzSignature g)
    (p : M) (v : TVec p) (zero : ∀ u : TVec p, g p u v = 0) : v = 0 := by
  obtain ⟨A,assembly⟩ := signature p
  let w : SpaceTimeModel := WithLp.toLp 2 (fun i => if i = 0 then -A v i else A v i)
  have w0 : w 0 = -(A v 0) := by
    change (if (0 : Ix4) = 0 then -A v 0 else A v 0) = _
    exact ite_eq_left rfl
  have ws (i : Fin 3) : w i.succ = A v i.succ := by
    change (if i.succ = 0 then -A v i.succ else A v i.succ) = _
    exact ite_eq_right (Fin.succ_ne_zero i)
  have h := zero (A.symm w)
  rw [assembly,A.apply_symm_apply,w0] at h
  simp only [ws,neg_mul,neg_neg] at h
  have hsNon : 0 ≤ ∑ i : Fin 3, A v i.succ * A v i.succ :=
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have c0 : A v 0 = 0 := by nlinarith only [h,hsNon]
  rw [c0,zero_mul,zero_add] at h
  have cs (i : Fin 3) : A v i.succ = 0 := by
    have hi : A v i.succ * A v i.succ ≤ ∑ j : Fin 3, A v j.succ * A v j.succ :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (A v j.succ))
        (Finset.mem_univ i)
    nlinarith only [hi,h]
  apply A.injective
  rw [map_zero]
  ext i
  change A v i = 0
  exact Fin.cases c0 cs i

variable [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem chartCenter_metric_isUnit_det (g : MetricField M) (signature : LorentzSignature g) (p : M) :
    IsUnit (coordTensor g p (extChartAt STModel p p)).det := by
  let G := coordTensor g p (extChartAt STModel p p)
  have ker (x : Ix4 → ℝ) (hz : G *ᵥ x = 0) : x = 0 := by
    let v : SpaceTimeModel := WithLp.toLp 2 x
    have right (u : TVec p) : g p u v = 0 := by
      let u₀ : SpaceTimeModel := u
      calc
        _ = (fun i => u₀ i) ⬝ᵥ (G *ᵥ x) := (chartCenter_tensor_pair g p u₀ v).symm
        _ = 0 := by rw [hz,dotProduct_zero]
    have zv := actualLorentz_no_right_kernel g signature p v right
    exact funext (fun i => congrArg (fun z : SpaceTimeModel => z i) zv)
  have injective : Function.Injective G.mulVec := by
    intro u v h
    apply sub_eq_zero.mp
    apply ker
    rw [Matrix.mulVec_sub, h, sub_self]
  exact G.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp injective)

end EMClassification

#print axioms EMClassification.actualLorentz_no_right_kernel
#print axioms EMClassification.chartCenter_metric_isUnit_det

open Matrix
open scoped BigOperators
namespace EMClassification

theorem emStress_written_matrix (g F : Cov2) (z : SpaceTimeModel) :
    Matrix.of (emStress g F z) =
      F z * ((g z)⁻¹ * (F z)ᵀ) -
        (((∑ a : Ix4, ∑ b : Ix4, F z a b * raiseTwo g F z a b) / 4) : ℝ) • g z := by
  ext i j
  simp only [emStress, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul]
  have first : (∑ a : Ix4, ∑ b : Ix4, F z i a * (g z)⁻¹ a b * F z j b) =
      ∑ a : Ix4, F z i a * ∑ b : Ix4, (g z)⁻¹ a b * F z j b := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact mul_assoc _ _ _
  rw [first]
  ring

theorem emStress_shadow_on_null (g F : Cov2) (z : SpaceTimeModel) (k : Ix4 → ℝ)
    (null : k ⬝ᵥ ((g z) *ᵥ k) = 0) :
    k ⬝ᵥ (Matrix.of (emStress g F z) *ᵥ k) =
      ((F z)ᵀ *ᵥ k) ⬝ᵥ ((g z)⁻¹ *ᵥ ((F z)ᵀ *ᵥ k)) := by
  rw [emStress_written_matrix, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, null, smul_zero, sub_zero]
  rw [← Matrix.mulVec_mulVec k (F z) ((g z)⁻¹ * (F z)ᵀ),
    ← Matrix.mulVec_mulVec k (g z)⁻¹ (F z)ᵀ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

end EMClassification

#print axioms EMClassification.emStress_written_matrix
#print axioms EMClassification.emStress_shadow_on_null

open Matrix
open scoped Manifold BigOperators
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualNullRicci_nonnegative
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (k : TVec p)
    (nonzero : k ≠ 0) (null : H.g p k k = 0) :
    let z := extChartAt STModel p p
    let k₀ : SpaceTimeModel := k
    let c : Ix4 → ℝ := fun i => k₀ i
    0 ≤ c ⬝ᵥ (Matrix.of (ricci (coordTensor H.g p) z) *ᵥ c) := by
  let z : SpaceTimeModel := extChartAt STModel p p
  let G := coordTensor H.g p
  let F := coordTensor H.F p
  let k₀ : SpaceTimeModel := k
  let c : Ix4 → ℝ := fun i => k₀ i
  let s : Ix4 → ℝ := (F z)ᵀ *ᵥ c
  let w : SpaceTimeModel := WithLp.toLp 2 ((G z)⁻¹ *ᵥ s)
  let a : Ix4 → ℝ := fun i => w i
  have out : (G z) *ᵥ a = s := by
    change (G z) *ᵥ ((G z)⁻¹ *ᵥ s) = s
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G z) (chartCenter_metric_isUnit_det H.g H.lorentz p),
      Matrix.one_mulVec]
  have alt : c ⬝ᵥ s = 0 := by
    change c ⬝ᵥ ((F z)ᵀ *ᵥ c) = 0
    rw [Matrix.mulVec_transpose,dotProduct_comm c (c ᵥ* F z),← Matrix.dotProduct_mulVec]
    exact (chartCenter_tensor_pair H.F p k₀ k₀).trans (H.F_alt p k)
  have orth : H.g p k w = 0 := by
    calc
      _ = c ⬝ᵥ ((G z) *ᵥ a) := (chartCenter_tensor_pair H.g p k₀ w).symm
      _ = c ⬝ᵥ s := by rw [out]
      _ = 0 := alt
  have stress : 0 ≤ c ⬝ᵥ (Matrix.of (emStress G F z) *ᵥ c) := by
    have hzero : c ⬝ᵥ ((G z) *ᵥ c) = 0 := (chartCenter_tensor_pair H.g p k₀ k₀).trans null
    rw [emStress_shadow_on_null G F z c hzero]
    change 0 ≤ s ⬝ᵥ a
    calc
      0 ≤ H.g p w w :=
        actualLorentz_nullPerp_nonnegative H.g H.lorentz p k w nonzero null orth
      _ = a ⬝ᵥ ((G z) *ᵥ a) := (chartCenter_tensor_pair H.g p w w).symm
      _ = s ⬝ᵥ a := by rw [out,dotProduct_comm a s]
  have target : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have phys := (H.equations p z target).1
  have ric : Matrix.of (ricci G z) = (2 : ℝ) • Matrix.of (emStress G F z) := by
    ext i j
    exact phys i j
  change 0 ≤ c ⬝ᵥ (Matrix.of (ricci G z) *ᵥ c)
  rw [ric,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_nonneg (by norm_num) stress

end EMClassification

#print axioms EMClassification.ClassificationInput.actualNullRicci_nonnegative
