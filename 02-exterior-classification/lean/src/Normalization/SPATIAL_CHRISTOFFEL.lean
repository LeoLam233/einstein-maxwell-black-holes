import TOD2_NORM_INTRINSIC_SPLIT_R3

/-! The true original intrinsic connection is read in ordinary
spatial coordinates, and its size follows from exactly the one
derivative of the given h and the same uniformly bounded inverse. -/
namespace EMClassification
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option maxRecDepth 3650
set_option maxHeartbeats 2700000

def normCutSpatialPartial (f : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  fderiv ℝ f x (endUnitAxis i)

theorem norm_original_endMatrixPair_ordinary_axes (B : Matrix Ix3 Ix3 ℝ) (i k : Ix3) :
    endMatrixPair B (endUnitAxis i) (endUnitAxis k)=B i k := by
  rw [norm_endPair_axis_left]
  unfold Matrix.mulVec dotProduct
  have ax (a b : Ix3) : endUnitAxis a b=(if a=b then 1 else 0) := rfl
  simp [ax,mul_ite]

theorem norm_original_true_spatial_Christoffel_axes
    (h : SpatialCov2) (x : SpaceModel) (k i j : Ix3) :
    normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k =
      ∑l,((h x)⁻¹) k l *
        (normCutSpatialPartial (fun y=>h y j l) x i+
         normCutSpatialPartial (fun y=>h y i l) x j-
         normCutSpatialPartial (fun y=>h y i j) x l)/2 := by
  change ((h x)⁻¹ *ᵥ normCutKoszulCov h x (endUnitAxis i) (endUnitAxis j)) k=_
  unfold Matrix.mulVec dotProduct normCutKoszulCov
  simp only [norm_original_endMatrixPair_ordinary_axes]
  apply Finset.sum_congr rfl
  intro l _
  change ((h x)⁻¹) k l *
      ((normCutSpatialPartial (fun y=>h y j l) x i+
       normCutSpatialPartial (fun y=>h y i l) x j-
       normCutSpatialPartial (fun y=>h y i j) x l)/2) = _
  ring

theorem norm_original_true_spatial_Christoffel_price
    (h : SpatialCov2) (x : SpaceModel) (H A : ℝ) (hH : 0≤H) (_hA : 0≤A)
    (hinv : ∀a b,|((h x)⁻¹) a b|≤H)
    (hder : ∀i j k,|normCutSpatialPartial (fun y=>h y i j) x k|≤A) (k i j : Ix3) :
    |normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤(9/2)*H*A := by
  rw [norm_original_true_spatial_Christoffel_axes]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑_l:Ix3,H*(3*A)/2 := by
      apply Finset.sum_le_sum
      intro l _
      let a := normCutSpatialPartial (fun y=>h y j l) x i
      let b := normCutSpatialPartial (fun y=>h y i l) x j
      let c := normCutSpatialPartial (fun y=>h y i j) x l
      have q : |a+b-c|≤3*A := by
        have v := (abs_sub (a+b) c).trans (add_le_add (abs_add_le a b) le_rfl)
        linarith only [v,hder j l i,hder i l j,hder i j l]
      change |((h x)⁻¹) k l * (a+b-c)/2|≤_
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (mul_le_mul (hinv k l) q (abs_nonneg _) hH) (by norm_num)
    _ = _ := by simp; ring

end
end EMClassification
#print axioms EMClassification.norm_original_true_spatial_Christoffel_axes
#print axioms EMClassification.norm_original_true_spatial_Christoffel_price
