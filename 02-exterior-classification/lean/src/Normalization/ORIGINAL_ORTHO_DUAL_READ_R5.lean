import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! The actual orthonormal frame chosen for the Hamiltonian
at a point expands incoming cut vectors by signed g-pairings.
The resulting price transfers Ricci and Faraday without
requiring derivatives of the chosen frame. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4250
local notation "F" => SpaceTimeModel

theorem norm_actual_orthonormal_frame_same_metric_expand
    (G : Cov2) (x : F) (e : Ix4→F)
    (ortho : ∀a b,chartB G x (e a) (e b)=normDFrame a b) (v : F) :
    v=∑a,(normFrameSign a*chartB G x (e a) v) • e a := by
  let P := normFrameRows e
  let w : Ix4→ℝ := fun k=>v k
  have gram : normFramePullMat P (G x)=normDFrame := norm_frame_gram_from_actual_ortho G x e ortho
  have Gunit : IsUnit (G x).det := by
    by_contra h
    have Z : (G x).det=0 := by by_contra hn; exact h (isUnit_iff_ne_zero.mpr hn)
    have D := congrArg Matrix.det gram
    have aux : IsUnit normDFrame.det := by
      have s := congrArg Matrix.det normDFrame_involution
      rw [Matrix.det_mul,Matrix.det_one] at s
      apply isUnit_iff_ne_zero.mpr
      intro h₀
      rw [h₀,zero_mul] at s
      exact zero_ne_one s
    simp only [normFramePullMat,Matrix.det_mul,Z,mul_zero,zero_mul] at D
    exact aux.ne_zero D.symm
  have inv := norm_frame_change_inverse P (G x) gram
  have val (i : Ix4) : ((P*(G x))*ᵥw) i=chartB G x (e i) v := by
    rw [chartB_eval]
    simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,P,normFrameRows,w]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  have dval (i : Ix4) : (normDFrame*ᵥ((P*(G x))*ᵥw)) i=
      normFrameSign i*chartB G x (e i) v := by
    simp only [Matrix.mulVec,dotProduct,normDFrame,Matrix.diagonal_apply,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ,ite_true]
    change normFrameSign i * ((P*(G x))*ᵥw) i=_
    rw [val i]
  have Z : (P.transpose*ᵥ(normDFrame*ᵥ((P*(G x))*ᵥw)))=w := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ←mul_assoc (P.transpose*normDFrame) P (G x),←inv,Matrix.nonsing_inv_mul _ Gunit,Matrix.one_mulVec]
  ext k
  change v k=(∑a,(normFrameSign a*chartB G x (e a) v) • e a) k
  have z := congrFun Z k
  change (∑a,e a k*(normDFrame*ᵥ((P*(G x))*ᵥw)) a)=v k at z
  let ev : F→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) k
  have evsum : (∑a,(normFrameSign a*chartB G x (e a) v) • e a) k=
      ∑a,(normFrameSign a*chartB G x (e a) v)*e a k := by
    change ev (∑a,(normFrameSign a*chartB G x (e a) v) • e a)=_
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [evsum,←z]
  apply Finset.sum_congr rfl
  intro a _
  rw [dval a,mul_comm]

theorem norm_actual_covariant_bilinear_price_of_expansions
    (B : ChartBilinear) (e : Ix4→F) (v w : F) (a b : Ix4→ℝ)
    (ve : v=∑i,a i • e i) (we : w=∑i,b i • e i)
    (A C : ℝ) (a0 : 0≤A)
    (ha : ∀i,|a i|≤A) (hb : ∀i,|b i|≤A)
    (P : ∀i j,|B (e i) (e j)|≤C) :
    |B v w|≤(4*A)^2*C := by
  have h₀ (i : Ix4) : |B (e i) w|≤4*A*C := by
    rw [we,map_sum]
    simp only [map_smul,smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤∑_k:Ix4,A*C := Finset.sum_le_sum (fun k _=>by
        rw [abs_mul]
        exact mul_le_mul (hb k) (P i k) (abs_nonneg _) a0)
      _ = _ := by simp;ring
  rw [ve,map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤∑_k:Ix4,A*(4*A*C) := Finset.sum_le_sum (fun k _=>by
      rw [abs_mul]
      exact mul_le_mul (ha k) (h₀ k) (abs_nonneg _) a0)
    _ = _ := by simp;ring

end
end EMClassification
#print axioms EMClassification.norm_actual_orthonormal_frame_same_metric_expand
#print axioms EMClassification.norm_actual_covariant_bilinear_price_of_expansions

