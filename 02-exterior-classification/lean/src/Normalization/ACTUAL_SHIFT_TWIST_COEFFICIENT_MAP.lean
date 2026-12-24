import TOD2_NORM_TRUE_STATIONARY_COEFFICIENTS_SMOOTH_R4

/-! The adapted transverse shift/twist expression is generated
on the same physical parameter set by the fixed b-dual and
true Gram root. In particular ell is linear in the same db. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 4200000
local notation "V3" => Fin 3→ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

def normActualStationaryCAt (f:ℝ) (b:V3) (h:M3) : TransverseMatrix :=
  let r := normActualStationaryGramCoordinates h b
  normActualPlanarTwistC (normActualFixedSpatialShiftLength h b) (normActualFixedSpatialLapse f h b)
    (normGramPositiveInverseRootAt r) (normGramPositiveRootAt r)

def normActualStationaryEllCoeffAt (f:ℝ) (b:V3) (h:M3) (i:Fin 2) (a z:Fin 3) : ℝ :=
  let r := normActualStationaryGramCoordinates h b
  let W := normGramPositiveRootAt r*normPhysicalPlanarQuarterTurn
  let u := normTransverseActualOrthoBasis b (normGramPositiveInverseRootAt r)
  ∑j:Fin 2,((normActualFixedSpatialLapse f h b)⁻¹*W i j)*
    (normActualFixedSpatialUnitShift h b a*u j z)

theorem norm_actual_stationary_C_and_ell_coefficients_are_smooth
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S:Set E) (O:IsOpen S) (f:E→ℝ) (h:E→M3) (b:E→V3)
    (hf:ContDiffOn ℝ ∞ f S)
    (hh:∀i j,ContDiffOn ℝ ∞ (fun x=>h x i j) S)
    (hb:∀i,ContDiffOn ℝ ∞ (fun x=>b x i) S)
    (hd:∀x∈S,(h x).det≠0) (bz:∀x∈S,b x 2≠0)
    (B:∀x∈S,0<normActualFixedSpatialShiftSquare (h x) (b x))
    (L:∀x∈S,0<f x+(normActualFixedSpatialShiftLength (h x) (b x))^2)
    (Gr:∀x∈S,let r:=normActualStationaryGramCoordinates (h x) (b x)
      0<r.1 ∧ 0<r.2.2 ∧ 0<r.1*r.2.2-r.2.1^2) :
    (∀i j,ContDiffOn ℝ ∞ (fun x=>normActualStationaryCAt (f x) (b x) (h x) i j) S) ∧
      ∀i a z,ContDiffOn ℝ ∞ (fun x=>normActualStationaryEllCoeffAt (f x) (b x) (h x) i a z) S := by
  obtain ⟨_,bs,ns,ys⟩ := norm_true_stationary_shift_lapse_smooth S f h b hf hh hb hd B L
  have nn (x:E) (hx:x∈S) : normActualFixedSpatialLapse (f x) (h x) (b x)≠0 :=
    (Real.sqrt_pos.mpr (L x hx)).ne'
  let r := fun x=>normActualStationaryGramCoordinates (h x) (b x)
  have rs : ContDiffOn ℝ ∞ r S := norm_true_stationary_spatial_gram_coordinates_smooth S h b hh hb bz
  have P := norm_true_stationary_Gram_pair_smooth_on_open S O r rs Gr
  have W (i j:Fin 2) : ContDiffOn ℝ ∞
      (fun x=>(normGramPositiveRootAt (r x)*normPhysicalPlanarQuarterTurn) i j) S := by
    simp only [Matrix.mul_apply]
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun k _=>(P i k).1.mul contDiffOn_const)
  have E₀ (i:Fin 2) (a:Fin 3) :
      ContDiffOn ℝ ∞ (fun x=>normTransverseActualHorizontal (b x) i a) S := by
    unfold normTransverseActualHorizontal
    exact contDiffOn_const.sub (((hb i.castSucc).div (hb 2) bz).mul contDiffOn_const)
  have U (i:Fin 2) (a:Fin 3) : ContDiffOn ℝ ∞
      (fun x=>normTransverseActualOrthoBasis (b x) (normGramPositiveInverseRootAt (r x)) i a) S := by
    unfold normTransverseActualOrthoBasis
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _ (fun j _=>(P i j).2.mul (E₀ j a))
  constructor
  · intro i j
    unfold normActualStationaryCAt normActualPlanarTwistC
    simp only [Matrix.smul_apply,smul_eq_mul]
    have R : ContDiffOn ℝ ∞ (fun x=>
        ((normGramPositiveRootAt (r x)*normPhysicalPlanarQuarterTurn)*normGramPositiveInverseRootAt (r x)) i j) S := by
      simp only [Matrix.mul_apply]
      exact norm_actual_contDiffOn_finite_sum S Finset.univ _
        (fun k _=>(W i k).mul (P k j).2)
    exact (bs.div ns nn).mul R
  · intro i a z
    unfold normActualStationaryEllCoeffAt
    exact norm_actual_contDiffOn_finite_sum S Finset.univ _
      (fun j _=>((ns.inv nn).mul (W i j)).mul ((ys a).mul (U j z)))

theorem norm_actual_stationary_ell_is_finite_physical_db
    (f:ℝ) (b:V3) (h:M3) (K:M3) (i:Fin 2) :
    let r := normActualStationaryGramCoordinates h b
    let Y := normActualFixedSpatialUnitShift h b
    let e := normTransverseActualOrthoBasis b (normGramPositiveInverseRootAt r)
    let d := fun j=>Y ⬝ᵥ (K *ᵥ e j)
    normActualPlanarTwistEll (normActualFixedSpatialLapse f h b) (normGramPositiveRootAt r) d i=
      ∑a:Fin 3,∑z:Fin 3,normActualStationaryEllCoeffAt f b h i a z*K a z := by
  intro r Y e d
  unfold normActualPlanarTwistEll normActualStationaryEllCoeffAt d
  simp only [Matrix.mulVec,dotProduct]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_C_and_ell_coefficients_are_smooth
#print axioms EMClassification.norm_actual_stationary_ell_is_finite_physical_db
