import TOD4_GRAPH_ACTUAL_REFLECTED_FACE_CONORMAL_PRICE_R3
import TOD4_GRAPH_FACE_ACTUAL_RINDLER_REGULAR_ZERO_TRACE_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A bounded corotating time uses one actual regular radial
scale, uniform across the angular chart and including its axis. -/
theorem actualGraph_same_physical_boost_radius_is_uniformly_comparable
    (κ ρ B : ℝ) (ρ0 : 0≤ρ) (B0 : 0≤B) (t : ℝ→ℝ) (T : |t ρ|≤B) :
    let R := Real.exp (|κ| * B)
    let x := actualGraphFaceRadialCoordinate κ t ρ
    1≤R ∧ ρ≤x ∧ x≤R*ρ := by
  intro R x
  have R1 : 1≤R := Real.one_le_exp (mul_nonneg (abs_nonneg _) B0)
  have U : |κ*t ρ|≤|κ| * B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left T (abs_nonneg _)
  have E : Real.exp (κ*t ρ)≤R := Real.exp_le_exp.mpr ((le_abs_self _).trans U)
  have F : Real.exp (-(κ*t ρ))≤R := Real.exp_le_exp.mpr ((neg_le_abs _).trans U)
  have C : Real.cosh (κ*t ρ)≤R := by
    rw [Real.cosh_eq]
    linarith only [E,F]
  exact ⟨R1,by change ρ≤ρ*Real.cosh (κ*t ρ)
               simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh (κ*t ρ)) ρ0,
    by change ρ*Real.cosh (κ*t ρ)≤R*ρ
       exact (mul_le_mul_of_nonneg_left C ρ0).trans_eq (mul_comm ρ R)⟩

/-- At the true reflected face of the same graph, the angular
normal component is paid by the actual zero trace, not by a
prescribed small lapse of the original interior family.
The bound converts the regular radial variable to its own
Rindler radius and stays valid at angular zeros. -/
theorem actualGraph_same_reflected_face_actual_boost_lapse_is_small_at_receding_radius
    (w : SpaceModel→ℝ) (p a er Z : SpaceModel)
    (κ Ω ρ B α H D M z : ℝ) (t : ℝ→ℝ) (ρ0 : 0≤ρ) (B0 : 0≤B) (T : |t ρ|≤B)
    (α0 : 0<α) (α1 : α≤1) (H0 : 0≤H) (D0 : 0≤D) (M0 : 0≤M) (z0 : 0≤z)
    (W : DifferentiableAt ℝ w a)
    (trace : (fun s : ℝ=>w (a+s • Z))=ᶠ[𝓝 0] (fun _ : ℝ=>0))
    (ncoef : ℝ) (nz : |ncoef|≤z) :
    let R := Real.exp (|κ| * B)
    let x := actualGraphFaceRadialCoordinate κ t ρ
    (x≤1) → (‖p-a‖=x) → (|w p|≤M*x) → (|fderiv ℝ w p er|≤D) →
    (‖fderiv ℝ w p-fderiv ℝ w a‖≤H*x^α) →
    |ncoef*(κ*x-fderiv ℝ w p ((κ*w p) • er+Ω • Z))|≤
      (z*(|κ| * (1+M*D)+|Ω| * H*‖Z‖)*R^α)*ρ^α := by
  intro R x x1 _px wp dp Hp
  obtain ⟨R1,rX,XR⟩ := actualGraph_same_physical_boost_radius_is_uniformly_comparable κ ρ B ρ0 B0 t T
  have x0 : 0≤x := ρ0.trans rX
  have rx : x≤x^α := by
    by_cases eq : x=0
    · rw [eq,Real.zero_rpow α0.ne']
    · simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne x0 (Ne.symm eq)) x1 α1)
  have W0 : fderiv ℝ w a Z=0 := actualGraph_zero_face_same_tangent_derivative w a Z W trace
  have AZ : |fderiv ℝ w p Z|≤H*x^α*‖Z‖ := by
    have K := (fderiv ℝ w p-fderiv ℝ w a).le_opNorm Z
    rw [sub_apply,W0,sub_zero,Real.norm_eq_abs] at K
    exact K.trans (mul_le_mul_of_nonneg_right Hp (norm_nonneg _))
  have hκ : |κ*(x-w p*fderiv ℝ w p er)|≤(|κ| * (1+M*D))*x^α := by
    have Ax : |x-w p*fderiv ℝ w p er|≤(1+M*D)*x := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg x0,abs_mul]
      exact (add_le_add le_rfl (mul_le_mul wp dp (abs_nonneg _) (mul_nonneg M0 x0))).trans_eq (by ring)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left Ax (abs_nonneg _)).trans
      (((mul_assoc |κ| (1+M*D) x).symm.le).trans
        (mul_le_mul_of_nonneg_left rx (by positivity)))
  have hΩ : |Ω*fderiv ℝ w p Z|≤(|Ω| * H*‖Z‖)*x^α := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left AZ (abs_nonneg _)).trans_eq (by ring)
  let Q := |κ| * (1+M*D)+|Ω| * H*‖Z‖
  have Q0 : 0≤Q := by dsimp [Q];positivity
  have val : |κ*x-fderiv ℝ w p ((κ*w p) • er+Ω • Z)|≤Q*x^α := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have eq : κ*x-(κ*w p*fderiv ℝ w p er+Ω*fderiv ℝ w p Z)=
        κ*(x-w p*fderiv ℝ w p er)-Ω*fderiv ℝ w p Z := by ring
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add hκ hΩ).trans_eq (by unfold Q;ring))
  have pow : x^α≤R^α*ρ^α := by
    rw [←Real.mul_rpow (zero_le_one.trans R1) ρ0]
    exact Real.rpow_le_rpow x0 XR α0.le
  rw [abs_mul]
  calc
    _ ≤ z*(Q*x^α) := mul_le_mul nz val (abs_nonneg _) z0
    _ ≤ z*(Q*(R^α*ρ^α)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pow Q0) z0
    _ = _ := by unfold Q; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_physical_boost_radius_is_uniformly_comparable
#print axioms EMClassification.Tod4.actualGraph_same_reflected_face_actual_boost_lapse_is_small_at_receding_radius
