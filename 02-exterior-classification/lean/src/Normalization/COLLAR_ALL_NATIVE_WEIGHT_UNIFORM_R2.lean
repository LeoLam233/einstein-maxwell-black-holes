import TOD2_NORM_ACTUAL_SAME_GRAPH_SCALAR_WORD_TRANSPORT_R3
import TOD2_NORM_TRANSVERSE_TRUE_HEIGHT_SMALLNESS

/-! Transfer each native 0,1,2 ordinary weight to the same
physical unscaled radius. All constants are selected before
the height, without a separate cutoff for each point or row. -/
namespace EMClassification
open Set Filter Function RadialLiftIVP
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4480
set_option maxHeartbeats 3600000

theorem norm_actual_true_plane_native_radius_weights
    (Z δ:ℝ) (z0:0<Z) (d0:0<δ)
    (v:NormPlane→ℝ) (V:∀x,|v x|≤normTransverseRadius Z x/4) (x:NormPlane) :
    let r := ‖normPhysicalUnscaledTransverseCollar Z v (0,x)‖
    let R := normTransverseRadius Z x
    0<R ∧ Z≤R ∧ R/2≤r ∧
      (∀n≥(0:ℝ),r^(-n-δ:ℝ)≤2^(n+δ)*R^(-n-δ:ℝ)) ∧
      r^(-1-δ/2:ℝ)≤2^(1+δ/2:ℝ)*R^(-1-δ/2:ℝ) := by
  intro r R
  have zR : Z≤R := (le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1
  have r0 : 0<R := z0.trans_le zR
  have q : normPhysicalTransverseCollarPoint Z v (0,x)=normPhysicalUnscaledTransverseCollar Z v (0,x) := by
    have e := norm_actual_physical_unscaled_same_collar Z z0 v (0,x)
    have id : normNormalizedFromPhysicalTransverse Z (0,x)=(0,x) := by simp [normNormalizedFromPhysicalTransverse]
    rwa [id] at e
  have m : ((0,x):NormTransverseCylinder)∈normOriginalTransverseUnitCollar (1/4) := by
    change (0:ℝ)∈Ioo (-(1/4)) (1/4)
    norm_num
  have c : R/2≤r := by
    have e := (norm_physical_normalized_collar_stays_far Z z0 v (0,x) V m).2.1
    rwa [q] at e
  refine ⟨r0,zR,c,fun n hn=>?_,?_⟩
  · have e := norm_physical_height_power_transfer R r (n+δ) r0 c (by positivity)
    simpa only [show -(n+δ)= -n-δ by ring] using e
  · have e := norm_physical_height_power_transfer R r (1+δ/2) r0 c (by positivity)
    simpa only [show -(1+δ/2)= -1-δ/2 by ring] using e

theorem norm_actual_true_plane_weight_times_powers (R δ:ℝ) (r0:0<R) :
    R*R^(-1-δ:ℝ)=R^(-δ:ℝ) ∧
      R^2*R^(-2-δ:ℝ)=R^(-δ:ℝ) ∧ R*R^(-1-δ/2:ℝ)=R^(-δ/2:ℝ) := by
  have mul (n q:ℝ) : R^n*R^(-n-q:ℝ)=R^(-q:ℝ) := by
    rw [←Real.rpow_add r0]
    congr 1
    ring
  refine ⟨?_,?_,?_⟩
  · simpa only [Real.rpow_one] using mul 1 δ
  · simpa only [Real.rpow_two] using mul 2 δ
  · simpa only [Real.rpow_one,show -(δ/2)= -δ/2 by ring] using mul 1 (δ/2)

end
end EMClassification
#print axioms EMClassification.norm_actual_true_plane_native_radius_weights
#print axioms EMClassification.norm_actual_true_plane_weight_times_powers
