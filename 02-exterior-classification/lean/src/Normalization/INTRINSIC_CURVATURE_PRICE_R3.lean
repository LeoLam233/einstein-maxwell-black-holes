import TOD2_NORM_GAUSS_CODAZZI_R2
import TOD2_NORM_SPATIAL_CHRISTOFFEL_DERIV_R5
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! Actual ordinary-coordinate intrinsic curvature and Codazzi
budget: ∂Γ + ΓΓ and ∂K + ΓK, using exclusively the geometry
of the unchanged original cut. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Matrix Manifold
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3800
local notation "E" => SpaceModel

theorem norm_cut_matrix_pair_left_slots (B : Matrix Ix3 Ix3 ℝ) (v : E) (j : Ix3) :
    endMatrixPair B v (endUnitAxis j)=∑i,B i j*v i := by
  unfold endMatrixPair
  have S (i k : Ix3) : endUnitAxis i k=(if i=k then 1 else 0) := rfl
  simp only [S,mul_ite,mul_zero,mul_one]
  have q (i : Ix3) : (∑k:Ix3, if j=k then B i k*v i else 0)=B i j*v i := by simp
  simp_rw [q]

theorem norm_cut_diff_axis_expansion (h : SpatialCov2) (x v : E) (i j : Ix3) :
    endMatrixDiff h x v i j=∑a,v a*endMatrixDiff h x (endUnitAxis a) i j := by
  change fderiv ℝ (fun y=>h y i j) x v=_
  conv_lhs => rw [←sum_smul_endUnitAxis v]
  simp only [map_sum,map_smul,smul_eq_mul,endMatrixDiff]

theorem norm_cut_intrinsic_Gamma_right_slots (h : SpatialCov2) (x v : E) (i k : Ix3) :
    normCutIntrinsicGamma h x (endUnitAxis i) v k=
      ∑j,normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k*v j := by
  change (∑l,((h x)⁻¹) k l*normCutKoszulCov h x (endUnitAxis i) v l)=
    ∑j,(∑l,((h x)⁻¹) k l*normCutKoszulCov h x (endUnitAxis i) (endUnitAxis j) l)*v j
  have p (l : Ix3) : normCutKoszulCov h x (endUnitAxis i) v l=
      ∑j,normCutKoszulCov h x (endUnitAxis i) (endUnitAxis j) l*v j := by
    unfold normCutKoszulCov
    rw [norm_cut_matrix_pair_left_slots, norm_original_endMatrixPair_ordinary_axes]
    rw [norm_endPair_axis_left]
    change ((∑j,endMatrixDiff h x (endUnitAxis i) j l*v j)+endMatrixDiff h x v i l-
      (∑j, endMatrixDiff h x (endUnitAxis l) i j*v j))/2=_
    rw [norm_cut_diff_axis_expansion h x v i l]
    simp only [norm_original_endMatrixPair_ordinary_axes]
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [p,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem norm_cut_intrinsic_coordinate_curvature_price (h : SpatialCov2) (x : E)
    (A B : ℝ) (hA : 0≤A)
    (value : ∀i j k,|normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k|≤A)
    (dΓ : ∀d i j k,|fderiv ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j) k)
      x (endUnitAxis d)|≤B)
    (reg : ∀i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) x)
    (i j k l : Ix3) :
    |normCutIntrinsicR (normCutIntrinsicGamma h) x (endUnitAxis i) (endUnitAxis j) (endUnitAxis k) l|
      ≤2*B+6*A^2 := by
  let L := normCutIntrinsicGamma h
  let a := endUnitAxis
  have der (p q s : Ix3) :
      (fderiv ℝ (fun y=>L y (a p) (a q)) x (a s)) l=
        fderiv ℝ (fun y=>L y (a p) (a q) l) x (a s) := by
    let ev : E→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) l
    have hv := ev.hasFDerivAt.comp x (reg p q).hasFDerivAt
    exact (congrArg (fun z:E→L[ℝ]ℝ=>z (a s)) hv.fderiv).symm
  have quad (p q s : Ix3) : |L x (a p) (L x (a q) (a s)) l|≤3*A^2 := by
    rw [norm_cut_intrinsic_Gamma_right_slots]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑_m:Ix3,A^2 := Finset.sum_le_sum (fun m _=>by
        rw [abs_mul,pow_two]
        exact mul_le_mul (value p m l) (value q s m) (abs_nonneg _) hA)
      _ = _ := by simp [pow_two]
  unfold normCutIntrinsicR
  change |(fderiv ℝ (fun y=>L y (a j) (a k)) x (a i)) l-
      (fderiv ℝ (fun y=>L y (a i) (a k)) x (a j)) l+
      L x (a i) (L x (a j) (a k)) l-L x (a j) (L x (a i) (a k)) l|≤_
  rw [der,der]
  have U := abs_sub (fderiv ℝ (fun y=>L y (a j) (a k) l) x (a i))
    (fderiv ℝ (fun y=>L y (a i) (a k) l) x (a j))
  have V := abs_add_le ((fderiv ℝ (fun y=>L y (a j) (a k) l) x (a i))-
    (fderiv ℝ (fun y=>L y (a i) (a k) l) x (a j))) (L x (a i) (L x (a j) (a k)) l)
  refine (abs_sub _ _).trans ?_
  linarith only [U,V,dΓ i j k l,dΓ j i k l,quad i j k,quad j i k]

end
end EMClassification
#print axioms EMClassification.norm_cut_intrinsic_Gamma_right_slots
#print axioms EMClassification.norm_cut_intrinsic_coordinate_curvature_price
