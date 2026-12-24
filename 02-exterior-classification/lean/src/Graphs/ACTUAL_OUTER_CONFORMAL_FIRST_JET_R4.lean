import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4
import TOD4_HORIZONTAL_SHARP_ACTUAL_MAXIMAL_FLUX_R4

/-! C30R outerdata: the actual graph-induced conformal tensor
has the original Cartesian first-jet rate. Both derivatives of
the scale and both derivatives of the covector are retained. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
theorem actualGraph_outer_conformal_cartesian_first_jet
    (Λ : SpaceModel→ℝ) (V : SpaceModel→Ix3→ℝ) (γ h : SpaceModel→Matrix Ix3 Ix3 ℝ)
    (x : SpaceModel) (r A B : ℝ) (r₀ : 0<r) (A₀ : 0≤A) (_B₀ : 0≤B)
    (same : ∀ i j,(fun y=>Λ y^2*h y i j)=ᶠ[𝓝 x](fun y=>γ y i j-Λ y^2*V y i*V y j))
    (da : DifferentiableAt ℝ Λ x) (dv : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x)
    (dg : ∀ i j,DifferentiableAt ℝ (fun y=>γ y i j) x)
    (a : |Λ x|≤A*r) (aD : ∀ k,|actualGraphAxisDerivative k Λ x|≤A)
    (v : ∀ i,|V x i|≤A/r^2) (vD : ∀ i k,|actualGraphAxisDerivative k (fun y=>V y i) x|≤A/r^3)
    (g : ∀ i j,|γ x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤B/r^2)
    (gD : ∀ i j k,|actualGraphAxisDerivative k (fun y=>γ y i j) x|≤B/r^3) :
    (∀ i j,|Λ x^2*h x i j-(1:Matrix Ix3 Ix3 ℝ) i j|≤(B+A^4)/r^2) ∧
    ∀ i j k,|actualGraphAxisDerivative k (fun y=>Λ y^2*h y i j) x|≤(B+4*A^4)/r^3 := by
  have q (i j : Ix3) : |Λ x^2*V x i*V x j|≤A^4/r^2 := by
    rw [abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ (A*r)^2*(A/r^2)*(A/r^2) := mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a 2) (v i) (abs_nonneg _) (sq_nonneg _))
        (v j) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [r₀.ne']
  constructor
  · intro i j
    have e := (same i j).self_of_nhds
    change Λ x^2*h x i j=γ x i j-Λ x^2*V x i*V x j at e
    rw [e,sub_right_comm]
    exact (abs_sub _ _).trans ((add_le_add (g i j) (q i j)).trans_eq (by ring))
  · intro i j k
    let D := fun f : SpaceModel→ℝ=>actualGraphAxisDerivative k f x
    have dm : DifferentiableAt ℝ (fun y=>Λ y^2*V y i*V y j) x := ((da.pow 2).mul (dv i)).mul (dv j)
    have read : D (fun y=>Λ y^2*h y i j)=D (fun y=>γ y i j)-
        (2*Λ x*D Λ*V x i*V x j+Λ x^2*D (fun y=>V y i)*V x j+Λ x^2*V x i*D (fun y=>V y j)) := by
      unfold D actualGraphAxisDerivative chartDirectional
      rw [(same i j).fderiv_eq]
      change (fderiv ℝ ((fun y=>γ y i j)-(fun y=>Λ y^2*V y i*V y j)) x) (endUnitAxis k)=_
      rw [fderiv_sub (dg i j) dm,_root_.sub_apply]
      have dy : (fderiv ℝ (fun y=>Λ y^2*V y i*V y j) x) (endUnitAxis k)=
          2*Λ x*(fderiv ℝ Λ x) (endUnitAxis k)*V x i*V x j+
          Λ x^2*(fderiv ℝ (fun y=>V y i) x) (endUnitAxis k)*V x j+
          Λ x^2*V x i*(fderiv ℝ (fun y=>V y j) x) (endUnitAxis k) := by
        have Dp : HasFDerivAt (fun y=>Λ y^2)
            ((2*Λ x) • fderiv ℝ Λ x) x := by
          convert da.hasFDerivAt.pow 2 using 1; norm_num
        have dp := ((Dp.mul (dv i).hasFDerivAt).mul (dv j).hasFDerivAt).fderiv
        change fderiv ℝ (fun y=>Λ y^2*V y i*V y j) x=_ at dp
        rw [dp]
        simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply]
        ring
      rw [dy]
    have p₁ : |2*Λ x*D Λ*V x i*V x j|≤2*A^4/r^3 := by
      have a' := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤2)
      rw [abs_mul,abs_mul,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
      calc
        _ ≤ (2*(A*r))*A*(A/r^2)*(A/r^2) := mul_le_mul
          (mul_le_mul (mul_le_mul a' (aD k) (abs_nonneg _) (by positivity)) (v i)
            (abs_nonneg _) (by positivity)) (v j) (abs_nonneg _) (by positivity)
        _ = _ := by field_simp [r₀.ne']
    have p₂ (l m : Ix3) : |Λ x^2*D (fun y=>V y l)*V x m|≤A^4/r^3 := by
      rw [abs_mul,abs_mul,abs_pow]
      calc
        _ ≤ (A*r)^2*(A/r^3)*(A/r^2) := mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a 2) (vD l k)
            (abs_nonneg _) (sq_nonneg _))
          (v m) (abs_nonneg _) (by positivity)
        _ = _ := by field_simp [r₀.ne']
    have p₃ : |Λ x^2*V x i*D (fun y=>V y j)|≤A^4/r^3 := by
      rw [show Λ x^2*V x i*D (fun y=>V y j)=Λ x^2*D (fun y=>V y j)*V x i by ring]
      exact p₂ j i
    change |D (fun y=>Λ y^2*h y i j)|≤_
    rw [read]
    apply (abs_sub _ _).trans
    have c := ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add p₁ (p₂ i j))) p₃))
    exact (add_le_add (gD i j k) c).trans_eq (by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_conformal_cartesian_first_jet
