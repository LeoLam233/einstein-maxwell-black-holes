import TOD2_ANY_END_KID_19_R3
import TOD2_NORM_ACTUAL_KID_FINITE_NORM_READ

/-! On an arbitrary marked original end the finite physical component
rows form one pair of genuine Killing transport functions. These
price rows consume neither T causality nor selected end stationarity
of a separate spacetime; the original T is used unchanged. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 1500000
local notation "E" => SpaceModel

variable {M S₀ : Type*} [TopologicalSpace M] [TopologicalSpace S₀]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S₀]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S₀]

def OriginalKIDEndContext.normOriginalKIDValueVec (H : OriginalKIDEndContext (M:=M) (S:=S₀)) :
    E→(Ix4→ℝ) := H.normOriginalGlobalKillingRows

def OriginalKIDEndContext.normOriginalKIDSkewVec (H : OriginalKIDEndContext (M:=M) (S:=S₀)) :
    E→(Ix4×Ix4→ℝ) := fun x k=>H.normOriginalGlobalKillingSkew x k.1 k.2

theorem OriginalKIDEndContext.norm_original_KID_vector_producer
    (H : OriginalKIDEndContext (M:=M) (S:=S₀)) :
    ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
      let T := H.normOriginalKIDValueVec
      let L := H.normOriginalKIDSkewVec
      let w := ‖x‖^(-1-H.selectedEnd.exponent:ℝ)
      let v := ‖x‖^(-2-H.selectedEnd.exponent:ℝ)
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ‖fderiv ℝ T x‖≤C*‖L x‖+C*w*‖T x‖ ∧
      ‖fderiv ℝ L x‖≤C*v*‖T x‖+C*w*‖L x‖ ∧
      ∀i:Ix3,∀a:Ix4,|fderiv ℝ T x (endUnitAxis i) a-L x (i.succ,a)|≤C*w*‖T x‖ := by
  obtain ⟨R,hR,C,c0,Ax⟩ := H.norm_original_full_KID_rates
  refine ⟨R,hR,3*C,by positivity,?_⟩
  intro x hx
  let T := H.normOriginalKIDValueVec
  let L := H.normOriginalKIDSkewVec
  let w := ‖x‖^(-1-H.selectedEnd.exponent:ℝ)
  let v := ‖x‖^(-2-H.selectedEnd.exponent:ℝ)
  let B := ‖T x‖
  let S := ‖L x‖
  have cT (i : Ix4) : ContDiffAt ℝ 1 (fun y=>T y i) x := (Ax x hx 0 i 0).1.1
  have cL (k : Ix4×Ix4) : ContDiffAt ℝ 1 (fun y=>L y k) x := (Ax x hx 0 k.1 k.2).1.2
  have dT (i : Ix4) := (cT i).differentiableAt (by decide)
  have dL (k : Ix4×Ix4) := (cL k).differentiableAt (by decide)
  have hT (i : Ix4) : |T x i|≤B := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (T x) i
  have hL (i j : Ix4) : |L x (i,j)|≤S := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (L x) (i,j)
  have bp (i : Ix3) (a b : Ix4) := (Ax x hx i a b).2 B S (norm_nonneg _) (norm_nonneg _) hT hL
  have W0 : 0≤w := Real.rpow_nonneg (norm_nonneg _) _
  have V0 : 0≤v := Real.rpow_nonneg (norm_nonneg _) _
  have dTV := norm_actual_finite_component_FDeriv_bound T x (C*S+C*w*B) (by positivity) dT
    (fun a i=>(bp i a 0).2.1)
  have dLV := norm_actual_finite_component_FDeriv_bound L x (C*v*B+C*w*S) (by positivity) dL
    (fun k i=>(bp i k.1 k.2).2.2)
  refine ⟨⟨contDiffAt_pi.mpr cT,contDiffAt_pi.mpr cL⟩,
    dTV.trans_eq (by ring),dLV.trans_eq (by ring),fun i a=>?_⟩
  change |fderiv ℝ T x (endUnitAxis i) a-L x (i.succ,a)|≤(3*C)*w*B
  rw [norm_actual_finite_component_FDeriv T x (endUnitAxis i) dT a]
  exact (bp i a 0).1.trans (by nlinarith only [show 0≤C*w*B by positivity])

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_KID_vector_producer
