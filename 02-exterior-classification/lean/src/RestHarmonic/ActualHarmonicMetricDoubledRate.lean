import integration_tod3.RestActualHarmonicSpatialPDE
import integration_tod3.RestActualHarmonicQuadraticSource
import TOD2_NORM_ORIGINAL_HARMONIC_MONOPOLE_ISOTROPIC_ROWS_R2

/-! The actual same-metric Euclidean source gains the doubled
decay exponent, not a separately posited Laplace datum. This
uses original g−η, the true inverse defect, DG, D²G and the
actual Maxwell field, all in the same harmonic chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_abs_sum_three (u : Ix3→ℝ) (B : ℝ) (H : ∀ i,|u i|≤B) :
    |∑ i : Ix3,u i|≤3*B := by
  have A : |∑ i : Ix3,u i|≤∑ i : Ix3,|u i| := by
    simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.univ) u
  refine (A.trans (Finset.sum_le_sum (fun i _=>H i))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  rfl

theorem rest_original_flat_involution :
    originalRestFlatMetric*originalRestFlatMetric=(1:Matrix Ix4 Ix4 ℝ) := by
  unfold originalRestFlatMetric
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal_apply,Matrix.one_apply]

theorem rest_original_flat_spatial_slot (a k : Ix3) :
    originalRestFlatMetric a.succ k.succ=if a=k then 1 else 0 := by
  fin_cases a <;> fin_cases k <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply,Fin.succ]

theorem rest_original_flat_slot_price (a b : Ix4) : |originalRestFlatMetric a b|≤1 := by
  fin_cases a <;> fin_cases b <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply]

theorem rest_actual_inverse_diff_same_flat
    (g : Cov2) (z : SpaceTimeModel) (hd : IsUnit (g z).det) :
    (g z)⁻¹-originalRestFlatMetric=(g z)⁻¹*(originalRestFlatMetric-g z)*originalRestFlatMetric := by
  have e : (g z)⁻¹*g z=1 := Matrix.nonsing_inv_mul _ hd
  rw [mul_sub,sub_mul,mul_assoc ((g z)⁻¹) originalRestFlatMetric originalRestFlatMetric,
    rest_original_flat_involution,e,mul_one,one_mul]

theorem rest_actual_inverse_flat_defect_slot_price
    (g : Cov2) (z : SpaceTimeModel) (K u : ℝ) (hd : IsUnit (g z).det)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hG : ∀ a b,|g z a b-originalRestFlatMetric a b|≤u) (a k : Ix4) :
    |restWrittenMetricInv g z a k-originalRestFlatMetric a k|≤16*K*u := by
  have E := congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a k) (rest_actual_inverse_diff_same_flat g z hd)
  change restWrittenMetricInv g z a k-originalRestFlatMetric a k=
    ∑ b : Ix4,(∑ d : Ix4,restWrittenMetricInv g z a d*(originalRestFlatMetric d b-g z d b))*
      originalRestFlatMetric b k at E
  rw [E]
  have P (d b : Ix4) : |originalRestFlatMetric d b-g z d b|≤u := by
    rw [abs_sub_comm]
    exact hG d b
  have J := rest_abs_sum_four _ (4*(K*u)*1) (fun b=>rest_abs_mul_two _ _ _ _
    (rest_abs_sum_four _ _ (fun d=>rest_abs_mul_two _ _ _ _ (hQ a d) (P d b)))
    (rest_original_flat_slot_price b k))
  exact J.trans_eq (by ring)

theorem rest_actual_Euclidean_defect_same_price_slot
    (g : Cov2) (z : SpaceTimeModel) (K u v : ℝ) (hd : IsUnit (g z).det)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hG : ∀ a b,|g z a b-originalRestFlatMetric a b|≤u) (i j : Ix4)
    (hE : ∀ a b : Ix3,|restWrittenMetricSecond g z a.succ b.succ i j|≤v) :
    |restWrittenEuclideanDefect g z i j|≤144*K*u*v := by
  have H (a k : Ix3) : |(if a=k then 1 else 0)-restWrittenMetricInv g z a.succ k.succ|≤16*K*u := by
    rw [←rest_original_flat_spatial_slot a k,abs_sub_comm]
    exact rest_actual_inverse_flat_defect_slot_price g z K u hd hQ hG a.succ k.succ
  unfold restWrittenEuclideanDefect
  exact (rest_abs_sum_three _ _ (fun a=>rest_abs_sum_three _ _
    (fun k=>rest_abs_mul_two _ _ _ _ (H a k) (hE a k)))).trans_eq (by ring)

theorem rest_same_metric_Euclidean_doubled_source_power
    (g F : Cov2) (W : SpaceModel→ℝ) (x : SpaceModel) (z : SpaceTimeModel) (i j : Ix4)
    (K b Ug Ud Uv Uf : ℝ) (r0 : 0<‖x‖)
    (hg : ∀ a b,ContDiffAt ℝ ∞ (fun y=>g y a b) z) (hd : IsUnit (g z).det)
    (hQ : ∀ a b,|restWrittenMetricInv g z a b|≤K)
    (hG : ∀ a b,|g z a b|≤K)
    (hU : ∀ a b₁,|g z a b₁-originalRestFlatMetric a b₁|≤Ug*‖x‖^(-b))
    (hD : ∀ a b₁ c,|restWrittenMetricFirst g z a b₁ c|≤Ud*‖x‖^(-1-b))
    (hV : ∀ a b₁ : Ix3,|restWrittenMetricSecond g z a.succ b₁.succ i j|≤Uv*‖x‖^(-2-b))
    (hF : ∀ a b₁,|F z a b₁|≤Uf*‖x‖^(-1-b))
    (eq : graphCoreLaplacian W x=
      2*restWrittenNonprincipalRicci g z i j-restWrittenHarmonicProduct g z i j-
        restWrittenHarmonicProduct g z j i-4*emStress g F z i j+restWrittenEuclideanDefect g z i j) :
    |graphCoreLaplacian W x|≤(4608*K^2*Ud^2+(64*K+256*K^3)*Uf^2+144*K*Ug*Uv)*‖x‖^(-2-2*b) := by
  let r := ‖x‖
  let d := Ud*r^(-1-b)
  let v := Uv*r^(-2-b)
  let u := Ug*r^(-b)
  let e := Uf*r^(-1-b)
  have S := rest_actual_harmonic_Einstein_source_quadratic g F z K d e hg hd hG hQ hD hF i j
  have P := rest_actual_Euclidean_defect_same_price_slot g z K u v hd hQ hU i j hV
  rw [eq]
  refine ((abs_add_le ..).trans (add_le_add S P)).trans_eq ?_
  have e1 : r^(-1-b)*r^(-1-b)=r^(-2-2*b) := by
    rw [←Real.rpow_add r0,show (-1-b)+(-1-b)= -2-2*b by ring]
  have e2 : r^(-b)*r^(-2-b)=r^(-2-2*b) := by
    rw [←Real.rpow_add r0,show (-b)+(-2-b)= -2-2*b by ring]
  calc
    _=(4608*K^2*Ud^2+(64*K+256*K^3)*Uf^2)*(r^(-1-b)*r^(-1-b))+
        (144*K*Ug*Uv)*(r^(-b)*r^(-2-b)) := by unfold d v u e; ring
    _=_ := by rw [e1,e2]; change _=(_)*r^(-2-2*b); ring

#print axioms rest_actual_inverse_flat_defect_slot_price
#print axioms rest_actual_Euclidean_defect_same_price_slot
#print axioms rest_same_metric_Euclidean_doubled_source_power
end
end EMClassification.Tod3.RestHarmonic
