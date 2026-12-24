import TOD4_DEGENERATE_END_ACTUAL_NH_COROTATING_BOX_R4

/-! In the same near-horizon model the standard time *covector*
is timelike, even though the coordinate time *vector* need not
be. The same Γ and W give its exact physical metric dual. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualNH_corotating_box_same_stationary_generator
    (Φ : ℝ×E→E) (p : actualNHSpacetimePhase E) (X : 0<p.2.1)
    (F : ℝ×E→L[ℝ]E) (D : HasFDerivAt Φ F (-Real.log p.2.1,p.2.2))
    (C : E→L[ℝ]E) (W Y Y' : E)
    (dt : F (1,0)=W) (dy : ∀ w,F (0,w)=C w) (commuteRead : C Y=Y') :
    fderiv ℝ (actualNHCorotatingBox Φ) p (1,0,Y)=(1,0,Y') := by
  rw [actualNH_corotating_box_actual_fderiv Φ p X F D C W dt dy]
  simp only [zero_div,add_zero,zero_smul,sub_zero,commuteRead]

def actualNHDegenerateTimeDual (Γ x : ℝ) (W : E) : actualNHSpacetimePhase E :=
  ((-1)/(Γ*x^2),0,(x/(Γ*x^2)) • W)

theorem actualNH_real_standard_time_covector_dual_in_same_metric
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (G : 0<Γ) (X : 0<x) (W : E)
    (v : actualNHSpacetimePhase E) :
    actualNHDegenerateStaticTimeModel γ Γ x W (actualNHDegenerateTimeDual Γ x W) v=v.1 := by
  let D := Γ*x^2
  have D₀ : D≠0 := (mul_pos G (sq_pos_of_pos X)).ne'
  have h : (actualNHDegenerateTimeDual Γ x W).2.2+(x*(actualNHDegenerateTimeDual Γ x W).1) • W=0 := by
    change (x/D) • W+(x*((-1)/D)) • W=0
    rw [←add_smul]
    have r : x/D+x*((-1)/D)=0 := by ring
    rw [r,zero_smul]
  unfold actualNHDegenerateStaticTimeModel
  rw [h,map_zero,zero_apply,add_zero]
  change Γ*(-x^2*((-1)/D)*v.1+0*v.2.1/x^2)=v.1
  rw [zero_mul,zero_div,add_zero]
  change Γ*(-x^2*((-1)/(Γ*x^2))*v.1)=v.1
  field_simp [G.ne',X.ne']

theorem actualNH_true_standard_time_has_strict_timelike_gradient
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (G : 0<Γ) (X : 0<x) (W : E) :
    let n := actualNHDegenerateTimeDual Γ x W
    actualNHDegenerateStaticTimeModel γ Γ x W n n<0 := by
  intro n
  rw [actualNH_real_standard_time_covector_dual_in_same_metric γ Γ x G X W n]
  change (-1)/(Γ*x^2)<0
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos G (sq_pos_of_pos X))

theorem actualNH_scaled_annulus_keeps_exact_same_time_and_angular_phase
    {S : Type*} (Φ : ℝ→S→S) (add : ∀ a b y,Φ (a+b) y=Φ a (Φ b y))
    (e z y : ℝ) (E : 0<e) (Y : 0<y) (q : S) :
    e*(z/e-1/(e*y))=z-1/y ∧
      Φ (-Real.log (e*y)) q=Φ (-Real.log e) (Φ (-Real.log y) q) := by
  constructor
  · field_simp [E.ne',Y.ne']
  · rw [Real.log_mul E.ne' Y.ne',neg_add,add]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_real_standard_time_covector_dual_in_same_metric
#print axioms EMClassification.Tod4.actualNH_true_standard_time_has_strict_timelike_gradient
#print axioms EMClassification.Tod4.actualNH_scaled_annulus_keeps_exact_same_time_and_angular_phase
