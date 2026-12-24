import TOD2_NORM_TRUE_WRITTEN_FRAME_R2
import Mathlib.Tactic.Linarith

/-! Raise the true covariant Killing components in the n,Je_i
frame. The time sign and the h⁻¹ tangent block are both read
from the original metric, and all coefficient costs are finite. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 4900000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutRaisedTangential (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (W : F) : E :=
  WithLp.toLp 2 ((h x)⁻¹ *ᵥ fun i=>chartB G (j x) W (fderiv ℝ j x (endUnitAxis i)))

theorem norm_original_frame_raise_actual_components
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (N W : F)
    (M : MetricConnectionAt G (j x))
    (hN : chartB G (j x) N N= -1)
    (orth : ∀u,chartB G (j x) N (fderiv ℝ j x u)=0)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (inv : IsUnit (h x).det) :
    W=(-chartB G (j x) W N) • N+
      fderiv ℝ j x (normCutRaisedTangential G j h x W) := by
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  obtain ⟨s,v,e⟩ := norm_original_normal_tangent_span g N J hN orth
    (norm_cut_immersion_injective_from_induced_det G j h x eh inv) W
  have time : -g W N=s := by
    rw [M.symm W N,e,map_add,map_smul,smul_eq_mul,hN,orth,mul_neg_one,add_zero,neg_neg]
  have tang (i : Ix3) : g W (J (endUnitAxis i))=((h x)*ᵥ(fun k=>v k)) i := by
    have zero : g N (J (endUnitAxis i))=0 := orth _
    simp only [e,map_add,_root_.add_apply,map_smul,_root_.smul_apply,smul_eq_mul,zero,mul_zero,zero_add]
    rw [M.symm (J v)]
    rw [←norm_cut_true_metric_all_slots G j h x (endUnitAxis i) v eh,norm_endPair_axis_left]
  have V : normCutRaisedTangential G j h x W=v := by
    change WithLp.toLp 2 ((h x)⁻¹ *ᵥ fun i=>g W (J (endUnitAxis i)))=v
    simp_rw [tang]
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ inv,Matrix.one_mulVec]
  rw [V,time,←e]

theorem norm_original_frame_raise_actual_tangent_price
    (G : Cov2) (j : E→F) (h : SpatialCov2) (x : E) (W : F)
    (A B : ℝ) (hA : 0≤A)
    (inv : ∀i j,|((h x)⁻¹) i j|≤A)
    (low : ∀i,|chartB G (j x) W (fderiv ℝ j x (endUnitAxis i))|≤B) (i : Ix3) :
    |normCutRaisedTangential G j h x W i|≤3*A*B := by
  change |∑ k,((h x)⁻¹) i k*chartB G (j x) W (fderiv ℝ j x (endUnitAxis k))|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤∑_k:Ix3,A*B := Finset.sum_le_sum (fun k _=>by
      rw [abs_mul]; exact mul_le_mul (inv i k) (low k) (abs_nonneg _) hA)
    _ = _ := by simp;ring

theorem norm_original_frame_transport_scalar_price
    (l : ℝ) (A B C : ℝ) (v w : Ix4→ℝ) (hB : 0≤B)
    (x : ℝ) (eq : x=l+∑i,v i*w i)
    (L : |l|≤A) (V : ∀i,|v i|≤B) (W : ∀i,|w i|≤C) :
    |x|≤A+4*B*C := by
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add L ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑_i:Ix4,B*C := Finset.sum_le_sum (fun i _=>by
      rw [abs_mul]; exact mul_le_mul (V i) (W i) (abs_nonneg _) hB)
    _ = _ := by simp;ring

end
end EMClassification
#print axioms EMClassification.norm_original_frame_raise_actual_components
#print axioms EMClassification.norm_original_frame_raise_actual_tangent_price
#print axioms EMClassification.norm_original_frame_transport_scalar_price

