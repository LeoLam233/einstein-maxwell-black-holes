import TOD2_NORM_TRUE_WRITTEN_FRAME_R2
import TOD2_NORM_SPATIAL_CHRISTOFFEL

/-! Actual moving cut frame connection: normal column h⁻¹K,
normal row K, tangent block Γ(h). All estimates can be in this
single fixed-rank chart; orthonormalizing a varying frame is
not required for Killing transport. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Matrix Topology Manifold
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 3200000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normOriginalCutConnCoeff (h K : SpatialCov2) (x : E) (i : Ix3) : Ix4→Ix4→ℝ :=
  Fin.cases
    (Fin.cases 0 (fun b=>normCutShapeOperator h K x (endUnitAxis i) b))
    (fun a=>Fin.cases (K x i a) (fun b=>normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis a) b))

theorem norm_cut_adapted_same_frame_connection_read
    (G : Cov2) (j N : E→F) (h K : SpatialCov2) (x : E) (i : Ix3)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det)
    (split : ∀U V,immersionSecond G j x U V=
      (fderiv ℝ j x) (normCutIntrinsicGamma h x U V)+endMatrixPair (K x) U V • N x)
    (orth : ∀ᶠ y in 𝓝 x,∀V,chartB G (j y) (N y) (fderiv ℝ j y V)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1) (a : Ix4) :
    normCutPullNabla G j (fun y=>normCutWrittenFrame j N y a) x (endUnitAxis i)=
      ∑b,normOriginalCutConnCoeff h K x i a b • normCutWrittenFrame j N x b := by
  have d := norm_cut_written_frame_derivative G j N h K x (endUnitAxis i) M hj hN eh hinv split orth unit
  induction a using Fin.cases with
  | zero =>
    rw [d.1,Fin.sum_univ_succ]
    change fderiv ℝ j x (normCutShapeOperator h K x (endUnitAxis i))=
      (0:ℝ) • N x+∑b:Ix3,(normCutShapeOperator h K x (endUnitAxis i) b) • (fderiv ℝ j x (endUnitAxis b))
    rw [zero_smul,zero_add]
    simp_rw [←map_smul]
    rw [←map_sum,sum_smul_endUnitAxis]
  | succ a =>
    rw [d.2 a,Fin.sum_univ_succ,norm_original_endMatrixPair_ordinary_axes]
    change fderiv ℝ j x (normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis a))+
      K x i a • N x=K x i a • N x+
        ∑b:Ix3,(normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis a) b) • (fderiv ℝ j x (endUnitAxis b))
    rw [add_comm]
    simp_rw [←map_smul]
    rw [←map_sum,sum_smul_endUnitAxis]

theorem norm_cut_adapted_actual_conn_slot_price (h K : SpatialCov2) (x : E) (i : Ix3)
    (A B C : ℝ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (inv : ∀a b,|((h x)⁻¹) a b|≤A) (k : ∀a b,|K x a b|≤B)
    (Γ : ∀d a b,|normCutIntrinsicGamma h x (endUnitAxis d) (endUnitAxis a) b|≤C) :
    ∀a b,|normOriginalCutConnCoeff h K x i a b|≤(3*A+1)*B+C := by
  have HB : 0≤3*A*B := by positivity
  have hl : 0≤(3*A+1)*B+C := by positivity
  intro a b
  induction a using Fin.cases <;> induction b using Fin.cases
  · change |(0:ℝ)|≤_
    simpa only [abs_zero] using hl
  · change |normCutShapeOperator h K x (endUnitAxis i) _|≤_
    unfold normCutShapeOperator
    change |∑l,((h x)⁻¹) _ l*endMatrixPair (K x) (endUnitAxis i) (endUnitAxis l)|≤_
    simp only [norm_original_endMatrixPair_ordinary_axes]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤∑_l:Ix3,A*B := Finset.sum_le_sum (fun l _=>by
        rw [abs_mul]; exact mul_le_mul (inv _ l) (k i l) (abs_nonneg _) hA)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        linarith only [hB,hC]
  · exact (k _ _).trans (by linarith only [HB,hC])
  · exact (Γ _ _ _).trans (by linarith only [HB,hB])

end
end EMClassification
#print axioms EMClassification.norm_cut_adapted_same_frame_connection_read
#print axioms EMClassification.norm_cut_adapted_actual_conn_slot_price
