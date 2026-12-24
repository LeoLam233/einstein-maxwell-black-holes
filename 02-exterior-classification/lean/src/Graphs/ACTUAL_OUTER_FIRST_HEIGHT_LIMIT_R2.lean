import TOD4_HORIZONTAL_SHARP_ACTUAL_LAPSE_SCALE_R3
import TOD4_AF_POTENTIAL_LIMIT_R7

/-! First asymptotic control on the actual horizontal graph.
The C30R contact inequality bounds the true angular velocity
and the exact lapse. No a priori decay of the graph is used. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_outer_velocity_from_same_lapse_bound
    (Λ m N w p r C S : ℝ) (r₀ : 0<r) (C₀ : 0<C) (L : r/C≤Λ)
    (S₀ : 0≤S) (mL : |m-Λ|≤S)
    (w₀ : 1≤w) (normP : 0≤p) (relation : (1-p^2)*w^2=1)
    (same : N=Λ*w) (cap : N≤m) :
    0≤w-1 ∧ w-1≤C*S/r ∧ p^2≤(2*C*S)/r ∧
    p≤Real.sqrt (2*C*S)*r^(-(1/2):ℝ) := by
  have w' : 0≤w-1 := sub_nonneg.mpr w₀
  have B : Λ*(w-1)≤S := by
    have h := cap
    rw [same] at h
    linarith only [h,(le_abs_self (m-Λ)).trans mL]
  have Bw : w-1≤C*S/r := by
    apply (le_div_iff₀ r₀).mpr
    have h := mul_le_mul_of_nonneg_right L w'
    have h' := mul_le_mul_of_nonneg_left (h.trans B) C₀.le
    rw [show C*(r/C*(w-1))=r*(w-1) by field_simp [C₀.ne']] at h'
    nlinarith only [h']
  have U : w+1≤2*w^2 := by nlinarith only [sq_nonneg (w-1),w₀]
  have ww : 0<w^2 := sq_pos_of_pos (zero_lt_one.trans_le w₀)
  have p₂ : p^2≤2*(w-1) := by
    apply (le_of_mul_le_mul_right _ ww)
    have e : p^2*w^2=(w-1)*(w+1) := by nlinarith only [relation]
    rw [e]
    exact (mul_le_mul_of_nonneg_left U w').trans_eq (by ring)
  have q : p^2≤(2*C*S)/r := p₂.trans
    ((mul_le_mul_of_nonneg_left Bw (by norm_num)).trans_eq (by ring))
  have Q : p≤Real.sqrt ((2*C*S)/r) := by
    have h := Real.sqrt_le_sqrt q
    rwa [Real.sqrt_sq normP] at h
  refine ⟨w',Bw,q,?_⟩
  rw [Real.sqrt_div (by positivity),Real.sqrt_eq_rpow r,div_eq_mul_inv,←Real.rpow_neg r₀.le] at Q
  exact Q

theorem actualGraph_outer_height_uniform_limit_from_original_gradient
    (u : SpaceModel→ℝ) (R C : ℝ) (R₀ : 0<R) (C₀ : 0≤C)
    (smooth : ContDiffOn ℝ 1 u {x : SpaceModel|R<‖x‖})
    (cost : ∀ x : SpaceModel,R<‖x‖→‖fderiv ℝ u x‖≤C*‖x‖^(-(3/2):ℝ))
    (e v : SpaceModel) (he : ‖e‖=1) (hv : ‖v‖=1) (hev : inner ℝ e v=0) :
    ∃ h : ℝ,∀ x : SpaceModel,max (2*R) (R+1)<‖x‖→
      ‖u x-h‖≤(C/(1/2)+6*C/(2:ℝ)^(-(3/2):ℝ))*‖x‖^(-(1/2):ℝ) := by
  have O : IsOpen {x : SpaceModel|R<‖x‖} := isOpen_lt continuous_const continuous_norm
  have dC : ContinuousOn (fderiv ℝ u) {x : SpaceModel|R<‖x‖} :=
    (smooth.fderiv_of_isOpen O (m:=0) (by simp)).continuousOn
  have hD (x : SpaceModel) (hx : R<‖x‖) :
      HasFDerivAt u (fderiv ℝ u x) x :=
    ((smooth.contDiffAt (O.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have z : (-1-(1/2):ℝ)= -(3/2) := by norm_num
  obtain ⟨h,_,receipt⟩ := originalFarPotential_uniform_limit u (fderiv ℝ u) R (1/2) C R₀
    (by norm_num) C₀ dC hD (fun x hx=>by rw [z]; exact cost x hx) e v he hv hev
  exact ⟨h,fun x hx=>by simpa only [z] using receipt x hx⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_velocity_from_same_lapse_bound
#print axioms EMClassification.Tod4.actualGraph_outer_height_uniform_limit_from_original_gradient
