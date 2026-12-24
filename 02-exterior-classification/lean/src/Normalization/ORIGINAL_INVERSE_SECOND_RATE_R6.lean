import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2
import TOD2_NORM_FAR_INVERSE_PRICE_R2

/-! Differentiate the existing exact inverse-metric jet one
more time on its true open cut. The inverse products recover
the original O₂ reserve with only the square w²≤v needed. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology
noncomputable section
set_option maxRecDepth 4210
set_option maxHeartbeats 2450000
local notation "SModel" => SpaceModel

theorem norm_original_spatial_inverse_second_directional_price
    (h : SpatialCov2) (O : Set SModel) (ho : IsOpen O)
    (reg : ∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (inv : ∀y∈O,IsUnit (h y).det)
    (x u v : SModel) (hx : x∈O) (i j : Ix3) (C w w₂ : ℝ)
    (c0 : 0≤C) (w0 : 0≤w) (v0 : 0≤w₂) (cross : w^2≤w₂)
    (base : ∀a b,|((h x)⁻¹) a b|≤2)
    (du : ∀a b,|normActualOrdinaryPartial (fun y=>h y a b) u x|≤C*w)
    (dv : ∀a b,|normActualOrdinaryPartial (fun y=>h y a b) v x|≤C*w)
    (d₂ : ∀a b,|normActualOrdinaryPartial (normActualOrdinaryPartial (fun y=>h y a b) u) v x|≤C*w₂) :
    |normActualOrdinaryPartial (normActualOrdinaryPartial (fun y=>((h y)⁻¹) i j) u) v x| ≤
      (1296*C^2+36*C)*w₂ := by
  let P := @normActualOrdinaryPartial SModel _ _
  let H := fun a b:Ix3=>fun y:SModel=>((h y)⁻¹) a b
  let U := fun a b:Ix3=>P (fun y=>h y a b) u
  let S := fun a b:Ix3=>fun y:SModel=>H i a y*U a b y*H b j y
  have C₁ (a b : Ix3) : DifferentiableAt ℝ (H a b) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn O h reg
      (fun y hy=>(inv y hy).ne_zero) a b).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have U₁ (a b : Ix3) : DifferentiableAt ℝ (U a b) x :=
    norm_actual_ordinary_partial_C1 _ x u
      (((reg a b).contDiffAt (ho.mem_nhds hx)).of_le (by simp))
  have L (a b : Ix3) : |P (H a b) v x|≤36*C*w := by
    have D := norm_original_far_derivative_inverse_price h O ho reg inv x v hx a b (C*w) base dv
    exact D.trans_eq (by ring)
  have E : P (H i j) u=ᶠ[𝓝 x] (fun y=>-(∑a:Ix3,∑b:Ix3,S a b y)) := by
    filter_upwards [ho.eventually_mem hx] with y hy
    have J := congrFun (congrFun (norm_original_spatial_inverse_directional h O ho reg inv y u hy) i) j
    rw [Matrix.neg_apply] at J
    change P (H i j) u y= -(∑b:Ix3,(∑a:Ix3,H i a y*U a b y)*H b j y) at J
    rw [J]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have PE : P (P (H i j) u) v x=P (fun y=>-(∑a:Ix3,∑b:Ix3,S a b y)) v x :=
    congrArg (fun L:SModel→L[ℝ]ℝ=>L v) E.fderiv_eq
  have DS (a b : Ix3) : DifferentiableAt ℝ (S a b) x :=
    ((C₁ i a).mul (U₁ a b)).mul (C₁ b j)
  have inner (a : Ix3) : DifferentiableAt ℝ (fun y=>∑b:Ix3,S a b y) x :=
    DifferentiableAt.fun_sum (fun b _=>DS a b)
  have EX (a : Ix3) : P (fun y=>∑b:Ix3,S a b y) v x=∑b:Ix3,P (S a b) v x := by
    have Q := congrArg (fun W:SModel→L[ℝ]ℝ=>W v)
      (fderiv_fun_sum (u:=Finset.univ) (fun b _=>DS a b))
    simpa only [P,normActualOrdinaryPartial,_root_.sum_apply] using Q
  have EY : P (fun y=>∑a:Ix3,∑b:Ix3,S a b y) v x=
      ∑a:Ix3,P (fun y=>∑b:Ix3,S a b y) v x := by
    have Q := congrArg (fun W:SModel→L[ℝ]ℝ=>W v)
      (fderiv_fun_sum (u:=Finset.univ) (fun a _=>inner a))
    simpa only [P,normActualOrdinaryPartial,_root_.sum_apply] using Q
  have EN : P (fun y=>-(∑a:Ix3,∑b:Ix3,S a b y)) v x=
      -(P (fun y=>∑a:Ix3,∑b:Ix3,S a b y) v x) := by
    have Q := congrArg (fun W:SModel→L[ℝ]ℝ=>W v)
      (fderiv_fun_neg (f:=fun y:SModel=>∑a:Ix3,∑b:Ix3,S a b y) (x:=x))
    simpa only [P,normActualOrdinaryPartial,_root_.neg_apply] using Q
  have price (a b : Ix3) : |P (S a b) v x|≤(144*C^2+4*C)*w₂ := by
    have G := norm_actual_ordinary_partial_mul (fun y=>H i a y*U a b y) (H b j) x v
      ((C₁ i a).mul (U₁ a b)) (C₁ b j)
    have F := norm_actual_ordinary_partial_mul (H i a) (U a b) x v (C₁ i a) (U₁ a b)
    change P (S a b) v x=P (fun y=>H i a y*U a b y) v x*H b j x+
      (H i a x*U a b x)*P (H b j) v x at G
    change P (fun y=>H i a y*U a b y) v x=P (H i a) v x*U a b x+
      H i a x*P (U a b) v x at F
    rw [G,F,add_mul]
    let t₁ := P (H i a) v x*U a b x*H b j x
    let t₂ := H i a x*P (U a b) v x*H b j x
    let t₃ := H i a x*U a b x*P (H b j) v x
    have T₁ : |t₁|≤72*C^2*w^2 := by
      unfold t₁
      rw [abs_mul,abs_mul]
      have A := mul_le_mul (L i a) (du a b) (abs_nonneg _) (by positivity : 0≤36*C*w)
      exact (mul_le_mul A (base b j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have T₂ : |t₂|≤4*C*w₂ := by
      unfold t₂
      rw [abs_mul,abs_mul]
      have A := mul_le_mul (base i a) (d₂ a b) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
      exact (mul_le_mul A (base b j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have T₃ : |t₃|≤72*C^2*w^2 := by
      unfold t₃
      rw [abs_mul,abs_mul]
      have A := mul_le_mul (base i a) (du a b) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
      exact (mul_le_mul A (L b j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    change |t₁+t₂+t₃|≤_
    have W := mul_le_mul_of_nonneg_left cross (by positivity : 0≤C^2)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by nlinarith only [T₁,T₂,T₃,W])
  change |P (P (H i j) u) v x|≤_
  rw [PE,EN,EY,abs_neg]
  simp_rw [EX]
  calc
    _≤∑a:Ix3,|∑b:Ix3,P (S a b) v x| := Finset.abs_sum_le_sum_abs _ _
    _≤∑_a:Ix3,∑_b:Ix3,(144*C^2+4*C)*w₂ :=
      Finset.sum_le_sum (fun a _=>(Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun b _=>price a b)))
    _=_ := by simp;ring

end
end EMClassification
#print axioms EMClassification.norm_original_spatial_inverse_second_directional_price

