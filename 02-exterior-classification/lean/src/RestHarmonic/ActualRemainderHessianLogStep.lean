import integration_tod3.RestActualOrdinaryRemainderInterior
import integration_tod3.RestActualExteriorSphericalStokes

/-! One true Hessian step for the sharp logarithmic remainder.
The source has two extra powers and its first derivative has
one further power, both supplied from the same physical field. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualOrdinaryLogRate (w : SpaceModel→ℝ) (k : ℕ) : Prop :=
  ∃ R,∃ A≥0,∀ x : SpaceModel,R<‖x‖ → |w x|≤A*((1+Real.log ‖x‖)/‖x‖^k)

def restActualOrdinaryPureRate (w : SpaceModel→ℝ) (k : ℕ) : Prop :=
  ∃ R,∃ A≥0,∀ x : SpaceModel,R<‖x‖ → |w x|≤A/‖x‖^k

theorem rest_actual_outer_affine_annulus_comparability
    (x y : SpaceModel) (r0 : 0<‖x‖) (hy : y∈ball (0:SpaceModel) 2) :
    ‖x‖/2≤‖restScaledAnnularMap x (‖x‖/4) y‖∧
      ‖restScaledAnnularMap x (‖x‖/4) y‖≤2*‖x‖ := by
  refine ⟨rest_actual_same_far_annulus_minimum_radius x y r0 hy,?_⟩
  have y2 : ‖y‖<2 := by simpa only [mem_ball,dist_zero_right] using hy
  unfold restScaledAnnularMap
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖x‖/4)]
  have G := mul_le_mul_of_nonneg_left y2.le (by positivity : 0≤‖x‖/4)
  linarith only [G,r0]

theorem rest_actual_rescaled_annulus_log_rate_compare
    (r s : ℝ) (r2 : 2≤r) (s1 : r/2≤s) (s2 : s≤2*r) (k : ℕ) :
    (1+Real.log s)/s^k≤(2:ℝ)^(k+1)*((1+Real.log r)/r^k) := by
  have r0 : 0<r := by linarith only [r2]
  have s0 : 0<s := (half_pos r0).trans_le s1
  have log0 : 0≤Real.log r := Real.log_nonneg (by linarith only [r2])
  have l₂ : Real.log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h := Real.log_le_log s0 s2
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) r0.ne'] at h
  have num : 1+Real.log s≤2*(1+Real.log r) := by linarith only [h,l₂,log0]
  have hp : 0<(r/2)^k := pow_pos (half_pos r0) _
  have hp' := pow_le_pow_left₀ (half_pos r0).le s1 k
  have Q := (div_le_div_of_nonneg_right num (pow_nonneg s0.le _)).trans
    (div_le_div_of_nonneg_left (by linarith only [log0]) hp hp')
  refine Q.trans_eq ?_
  rw [div_pow,pow_succ]
  field_simp [r0.ne']

theorem rest_actual_ordinary_Hessian_propagates_sharp_log_rate
    (s₀ : ℝ) (u f : SpaceModel→ℝ) (k : ℕ)
    (U : ContDiffOn ℝ ∞ u (restActualExteriorOpen s₀))
    (F : ContDiffOn ℝ ∞ f (restActualExteriorOpen s₀))
    (eq : EqOn (graphCoreLaplacian u) f (restActualExteriorOpen s₀))
    (price : restActualOrdinaryLogRate u k)
    (source : restActualOrdinaryPureRate f (k+2))
    (src1 : ∀ a : Ix3,restActualOrdinaryPureRate (graphDir (endUnitAxis a) f) (k+3)) :
    ∀ a b : Ix3,restActualOrdinaryLogRate (fun x=>graphCoreHessian u x a b) (k+2) := by
  obtain ⟨R,A,A0,P⟩ := price
  obtain ⟨T,B,B0,Q⟩ := source
  obtain ⟨T₀,B₀,B₀0,Q₀⟩ := src1 0
  obtain ⟨T₁,B₁,B₁0,Q₁⟩ := src1 1
  obtain ⟨T₂,B₂,B₂0,Q₂⟩ := src1 2
  obtain ⟨K,K0,H⟩ := rest_actual_unit_flat_interior_Hessian_from_zeroth_and_source_C1
  let M := max (max s₀ R) (max T (max T₀ (max T₁ (max T₂ 1))))
  let C := B+B₀+B₁+B₂
  have C0 : 0≤C := by unfold C; positivity
  have base (x : SpaceModel) (hx : M<‖x‖) : |f x|≤C/‖x‖^(k+2) :=
    (Q x (((le_max_left T _).trans (le_max_right _ _)).trans_lt hx)).trans
      (div_le_div_of_nonneg_right (by unfold C; linarith only [B₀0,B₁0,B₂0]) (pow_nonneg (norm_nonneg _) _))
  have deriv (x : SpaceModel) (hx : M<‖x‖) (a : Ix3) :
      |graphDir (endUnitAxis a) f x|≤C/‖x‖^(k+3) := by
    have hT₀ : T₀≤M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hT₁ : T₁≤M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hT₂ : T₂≤M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
    have pos : 0≤‖x‖^(k+3) := pow_nonneg (norm_nonneg _) _
    fin_cases a
    · exact (Q₀ x (hT₀.trans_lt hx)).trans (div_le_div_of_nonneg_right (by unfold C; linarith only [B0,B₁0,B₂0]) pos)
    · exact (Q₁ x (hT₁.trans_lt hx)).trans (div_le_div_of_nonneg_right (by unfold C; linarith only [B0,B₀0,B₂0]) pos)
    · exact (Q₂ x (hT₂.trans_lt hx)).trans (div_le_div_of_nonneg_right (by unfold C; linarith only [B0,B₀0,B₁0]) pos)
  let A' := (2:ℝ)^(k+1)*A
  let B' := (2:ℝ)^(k+3)*C
  let K' := 16*K*(A'+B')
  have A'0 : 0≤A' := by unfold A'; positivity
  have B'0 : 0≤B' := by unfold B'; positivity
  have K'0 : 0≤K' := by unfold K'; positivity
  intro a b
  refine ⟨4*M,K',K'0,?_⟩
  intro x hx
  let r := ‖x‖
  let ρ := r/4
  let φ := restScaledAnnularMap x ρ
  let w := restUncenteredAnnularScalar u x ρ
  let g := fun y=>ρ^2*restUncenteredAnnularScalar f x ρ y
  have M1 : 1≤M := (le_max_right T₂ 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
  have r2 : 2≤r := by linarith only [M1,hx]
  have r0 : 0<r := by linarith only [r2]
  have p0 : 0<ρ := div_pos r0 (by norm_num)
  have Mlt : M<r/2 := by linarith only [M1,hx]
  have far (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 2) :
      r/2≤‖φ y‖∧‖φ y‖≤2*r := rest_actual_outer_affine_annulus_comparability x y r0 hy
  have hM (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 2) : M<‖φ y‖ := Mlt.trans_le (far y hy).1
  have maps : MapsTo φ (ball 0 2) (restActualExteriorOpen s₀) :=
    fun y hy=>((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hM y hy)
  have W : ContDiffOn ℝ ∞ w (ball 0 2) := U.comp (rest_actual_scaled_annular_map_contDiff x ρ).contDiffOn maps
  have F' : ContDiffOn ℝ ∞ (restUncenteredAnnularScalar f x ρ) (ball 0 2) :=
    F.comp (rest_actual_scaled_annular_map_contDiff x ρ).contDiffOn maps
  have G : ContDiffOn ℝ ∞ g (ball 0 2) := contDiffOn_const.mul F'
  have sub : ball (0:SpaceModel) 1⊆ball 0 2 := ball_subset_ball (by norm_num)
  let U' := A'*((1+Real.log r)/r^k)
  let S' := B'/r^k
  have U'0 : 0≤U' := mul_nonneg A'0 (div_nonneg
    (add_nonneg zero_le_one (Real.log_nonneg (by linarith only [r2]))) (pow_nonneg r0.le _))
  have S'0 : 0≤S' := by unfold S'; positivity
  have w0 (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) : |w y|≤U' := by
    have xR := ((le_max_right s₀ R).trans (le_max_left _ _)).trans_lt (hM y (sub hy))
    have f := far y (sub hy)
    exact (P (φ y) xR).trans ((mul_le_mul_of_nonneg_left
      (rest_actual_rescaled_annulus_log_rate_compare r (‖φ y‖) r2 f.1 f.2 k) A0).trans_eq (by unfold U' A'; ring))
  have g0 (y : SpaceModel) (hy : y∈ball (0:SpaceModel) 1) :
      |g y|≤S'∧∀ a : Ix3,|graphDir (endUnitAxis a) g y|≤S' := by
    have p := (far y (sub hy)).1
    have y1 := hM y (sub hy)
    have z : 0<r/2 := half_pos r0
    have rρ : ρ≤r := by unfold ρ; linarith only [r0]
    have powPrice (l : ℕ) : C/‖φ y‖^l≤C/(r/2)^l :=
      div_le_div_of_nonneg_left C0 (pow_pos z _) (pow_le_pow_left₀ z.le p _)
    have h₀ : ρ^2*(C/(r/2)^(k+2))≤S' := by
      have P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p0.le rρ 2)
        (div_nonneg C0 (pow_nonneg z.le (k+2)))
      have e : r^2*(C/(r/2)^(k+2))=(2:ℝ)^(k+2)*C/r^k := by
        rw [div_pow,pow_add r k 2]
        field_simp [r0.ne']
      exact P.trans (e.trans_le (by
        unfold S' B'
        apply div_le_div_of_nonneg_right _ (pow_nonneg r0.le _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega)) C0))
    have h₁ : ρ^3*(C/(r/2)^(k+3))≤S' := by
      have P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p0.le rρ 3)
        (div_nonneg C0 (pow_nonneg z.le (k+3)))
      have e : r^3*(C/(r/2)^(k+3))=S' := by
        unfold S' B'
        rw [div_pow,pow_add r k 3]
        field_simp [r0.ne']
      exact P.trans_eq e
    constructor
    · change |ρ^2*f (φ y)|≤S'
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left ((base (φ y) y1).trans (powPrice (k+2))) (sq_nonneg _)).trans h₀
    · intro a
      have d := rest_actual_uncentered_annular_direction f x y (endUnitAxis a) ρ
        (((F (φ y) (maps (sub hy))).contDiffAt ((rest_actual_exterior_isOpen s₀).mem_nhds (maps (sub hy)))).differentiableAt (by simp))
      have dg := (((F' y (sub hy)).contDiffAt (isOpen_ball.mem_nhds (sub hy))).differentiableAt (by simp)).hasFDerivAt.const_mul (ρ^2)
      have GE : graphDir (endUnitAxis a) g y=ρ^3*graphDir (endUnitAxis a) f (φ y) := by
        unfold graphDir
        rw [dg.fderiv,smul_apply,smul_eq_mul]
        change ρ^2*graphDir (endUnitAxis a) (restUncenteredAnnularScalar f x ρ) y=_
        rw [d,pow_succ]
        change ρ^2*(ρ*graphDir (endUnitAxis a) f (φ y))=(ρ^2*ρ)*graphDir (endUnitAxis a) f (φ y)
        ring
      rw [GE,abs_mul,abs_of_nonneg (pow_nonneg p0.le _)]
      exact (mul_le_mul_of_nonneg_left ((deriv (φ y) y1 a).trans (powPrice (k+3))) (pow_nonneg p0.le _)).trans h₁
  have Lap : EqOn (graphCoreLaplacian w) g (ball 0 1) := by
    intro y hy
    have E := rest_actual_ordinary_Laplacian_derivative_true_scale (ball 0 2)
      (restActualExteriorOpen s₀) isOpen_ball (rest_actual_exterior_isOpen s₀)
      u U x ρ maps [] y (sub hy)
    change graphCoreLaplacian w y=ρ^2*graphCoreLaplacian u (φ y) at E
    rw [E,eq (maps (sub hy))]
    rfl
  have Hq := H w g U' S' U'0 S'0 (W.of_le (by simp)) (G.of_le (by simp)) w0 g0 Lap a b
  have θ : φ 0=x := by simp [φ,restScaledAnnularMap]
  have uC := (U (φ 0) (maps (mem_ball_self (by norm_num)))).contDiffAt
    ((rest_actual_exterior_isOpen s₀).mem_nhds (maps (mem_ball_self (by norm_num))))
  have uD : ∀ᶠ y in 𝓝 (φ 0),DifferentiableAt ℝ u y :=
    ((rest_actual_exterior_isOpen s₀).eventually_mem (maps (mem_ball_self (by norm_num)))).mono
      (fun y hy=>((U y hy).contDiffAt ((rest_actual_exterior_isOpen s₀).mem_nhds hy)).differentiableAt (by simp))
  have D := rest_actual_uncentered_annular_Hessian u x 0 ρ (uC.of_le (by simp)) uD a b
  change graphCoreHessian w 0 a b=ρ^2*graphCoreHessian u (φ 0) a b at D
  rw [θ] at D
  rw [D,abs_mul,abs_of_nonneg (sq_nonneg _)] at Hq
  have E : |graphCoreHessian u x a b|≤K*(U'+S')/ρ^2 :=
    (le_div_iff₀ (sq_pos_of_pos p0)).2 (by simpa only [mul_comm (|graphCoreHessian u x a b|)] using Hq)
  have log0 := Real.log_nonneg (by linarith only [r2] : (1:ℝ)≤r)
  have Sb : S'≤B'*((1+Real.log r)/r^k) := by
    unfold S'
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg B'0 log0]) (pow_nonneg r0.le _)
  refine E.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl Sb) K0)
    (sq_nonneg ρ)).trans_eq ?_)
  change K*(U'+B'*((1+Real.log r)/r^k))/ρ^2=K'*((1+Real.log r)/r^(k+2))
  unfold U' K' ρ
  rw [pow_add]
  field_simp [r0.ne']
  ring

#print axioms rest_actual_outer_affine_annulus_comparability
#print axioms rest_actual_rescaled_annulus_log_rate_compare
#print axioms rest_actual_ordinary_Hessian_propagates_sharp_log_rate
end
end EMClassification.Tod3.RestHarmonic
