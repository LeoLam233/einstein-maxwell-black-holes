import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2

/-! Same physical cut KID transport paid in two independent estimates:
 dT uses one actual connection coefficient; dL uses two and a
 contraction of real curvature with the raised actual Killing vector. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 1900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_four_slots_bounded_scalar_pairing (a b : Ix4→ℝ) (A B : ℝ)
    (hA : 0≤A) (ha : ∀i,|a i|≤A) (hb : ∀i,|b i|≤B) :
    |∑i,a i*b i|≤4*A*B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤∑_i:Ix4,A*B := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]
      exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hA)
    _ = _ := by simp;ring

theorem norm_four_slots_actual_linear_read_price
    (P : F→ₗ[ℝ]ℝ) (Q : F→ℝ) (same : ∀w,P w=Q w)
    (e : Ix4→F) (u : Ix4→ℝ) (W : F) (expansion : W=∑i,u i • e i)
    (A B : ℝ) (hA : 0≤A) (hu : ∀i,|u i|≤A) (hQ : ∀i,|Q (e i)|≤B) :
    |Q W|≤4*A*B := by
  rw [←same W,expansion,map_sum]
  simp only [map_smul,smul_eq_mul]
  simp only [same]
  exact norm_four_slots_bounded_scalar_pairing u (fun i=>Q (e i)) A B hA hu hQ

theorem norm_cut_actual_killing_value_budget
    (G : Cov2) (j N : E→F) (T : F→F) (x : E)
    (i : Ix3) (a : Ix4) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hT : ContDiffAt ℝ (1+1) T (j x)) (kill : normKillingNear G T (j x))
    (A B S : ℝ) (hA : 0≤A) (C : Ix4→ℝ) (cBound : ∀b,|C b|≤A)
    (conn : normCutPullNabla G j (fun y=>normCutWrittenFrame j N y a) x (endUnitAxis i)=
      ∑b,C b • normCutWrittenFrame j N x b)
    (val : ∀b,|normCutKillingComponent G j N T x b|≤B)
    (skew : |normCutKillingSkew G j N T x i.succ a|≤S) :
    |fderiv ℝ (fun y=>normCutKillingComponent G j N T y a) x (endUnitAxis i)|≤S+4*A*B := by
  let e := normCutWrittenFrame j N x
  let W := normCutPullNabla G j (fun y=>normCutWrittenFrame j N y a) x (endUnitAxis i)
  let P := (chartB G (j x) (T (j x))).toLinearMap
  let Q := fun w=>chartB G (j x) (T (j x)) w
  have cost := norm_four_slots_actual_linear_read_price P Q (fun _=>rfl) e C W conn A B hA cBound val
  have D := (norm_cut_actual_Killing_component_first_derivatives G j N T x i a a M hj hN hT kill).1
  rw [D]
  exact (abs_add_le _ _).trans (add_le_add skew cost)

theorem norm_cut_actual_killing_skew_connection_left
    (G : Cov2) (j N : E→F) (T : F→F) (x : E) (a : Ix4)
    (W : F) (C : Ix4→ℝ) (expansion : W=∑k,C k • normCutWrittenFrame j N x k)
    (A S : ℝ) (hA : 0≤A) (cBound : ∀k,|C k|≤A)
    (hL : ∀k,|normCutKillingSkew G j N T x k a|≤S) :
    |chartB G (j x) (normChartNabla G T (j x) W) (normCutWrittenFrame j N x a)|≤4*A*S := by
  let g := chartB G (j x)
  let e := normCutWrittenFrame j N x
  let P := ((g.flip (e a)).comp (normChartNablaAsLinear G T (j x))).toLinearMap
  let Q := fun w=>g (normChartNabla G T (j x) w) (e a)
  exact norm_four_slots_actual_linear_read_price P Q (fun _=>rfl) e C W expansion A S hA cBound hL

theorem norm_cut_actual_killing_skew_connection_right
    (G : Cov2) (j N : E→F) (T : F→F) (x : E) (a : Ix4)
    (W : F) (C : Ix4→ℝ) (expansion : W=∑k,C k • normCutWrittenFrame j N x k)
    (A S : ℝ) (hA : 0≤A) (cBound : ∀k,|C k|≤A)
    (hL : ∀k,|normCutKillingSkew G j N T x a k|≤S) :
    |chartB G (j x) (normChartNabla G T (j x) (normCutWrittenFrame j N x a)) W|≤4*A*S := by
  let g := chartB G (j x)
  let e := normCutWrittenFrame j N x
  let P := (g (normChartNabla G T (j x) (e a))).toLinearMap
  let Q := g (normChartNabla G T (j x) (e a))
  exact norm_four_slots_actual_linear_read_price P Q (fun _=>rfl) e C W expansion A S hA cBound hL

end
end EMClassification
#print axioms EMClassification.norm_cut_actual_killing_value_budget
#print axioms EMClassification.norm_cut_actual_killing_skew_connection_left
#print axioms EMClassification.norm_cut_actual_killing_skew_connection_right

