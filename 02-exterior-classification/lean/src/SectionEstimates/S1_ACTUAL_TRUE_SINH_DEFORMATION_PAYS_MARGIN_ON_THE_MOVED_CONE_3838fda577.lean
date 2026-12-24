import TOD4_TOD5_S1_ACTUAL_MOVED_TRUE_CONE_PAYS_ONLY_LINEAR_HEIGHT_COST_BY_OLD_OBSERVER_PUSH_R2

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a differentiability point of the old weak graph, this is
the actual sinh-deformed conormal tested against the genuine
moved native causal vector. The old observer pushes the vector
back to the original cone, where the actual temporal derivative
pays the cost. The cone movement is proportional to the same
height displacement, not to an unrelated error. -/
theorem actualS1_same_sinh_height_pays_explicit_uniform_margin_on_each_moved_original_unit_state
    (s : E→ℝ) (τ : ℝ×E→ℝ) (x : E)
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ τ (s x,x))
    (g : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ) (u W : ℝ×E)
    (a ε c C κ L0s D : ℝ) (a0 : 0<a) (ε0 : 0<ε) (c0 : 0<c) (k0 : 0<κ) (L0s0 : 0≤L0s)
    (move : C≤2*L0s*κ) (D0 : 0≤D) (large : 4*L0s*D≤a*c)
    (weak : ∀ v : ℝ×E,g v v≤0→g v W<0→0≤v.1-fderiv ℝ s x v.2)
    (temporal : ∀ v : ℝ×E,g v v≤0→g v W<0→c*‖v‖≤fderiv ℝ τ (s x,x) v)
    (time : g W W≤0) (sym : g W u=g u W) (cross : g u W≤-κ) (unit : ‖u‖=1) :
    let z := a*τ (s x,x)
    let d := ε*|Real.sinh z|
    let k := ε*a*Real.cosh z
    let t := WedgeEdge.originalTemporalHeightDeformation s τ a ε
    0≤1-k*fderiv ℝ τ (s x,x) (1,0) →
    g u u≤C*d → L0s*d*‖W‖≤1/2 →
    W.1-fderiv ℝ t x W.2≤D →
    ε*a*c/4≤u.1-fderiv ℝ t x u.2 := by
  intro z d k t coef loss small cost
  let L : (ℝ×E)→L[ℝ]ℝ :=
    ContinuousLinearMap.fst ℝ ℝ E-(fderiv ℝ t x).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have LV (v : ℝ×E) : L v=v.1-fderiv ℝ t x v.2 := rfl
  have k0' : 0<k := mul_pos (mul_pos ε0 a0) (Real.cosh_pos z)
  have r0 : 0≤d := mul_nonneg ε0.le (abs_nonneg _)
  have A (v : ℝ×E) (F : g v v≤0) (G : g v W<0) : (k*c)*‖v‖≤L v := by
    rw [LV, WedgeEdge.original_deformed_height_actual_conormal s τ a ε x hs ht v]
    change (k*c)*‖v‖≤
      (1-k*fderiv ℝ τ (s x,x) (1,0))*(v.1-fderiv ℝ s x v.2)+k*fderiv ℝ τ (s x,x) v
    have B := mul_le_mul_of_nonneg_left (temporal v F G) k0'.le
    have N := mul_nonneg coef (weak v F G)
    nlinarith only [B,N]
  have M := actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
    g u W L d C κ L0s (k*c) D r0 k0 L0s0 move (mul_nonneg k0'.le c0.le) loss time sym cross unit small A cost
  have SC : |Real.sinh z|≤Real.cosh z := by
    rw [abs_le]
    have T := Real.cosh_sq_sub_sinh_sq z
    have Q := Real.cosh_pos z
    constructor <;> nlinarith only [T,Q]
  have cosh1 : 1≤Real.cosh z := by
    have T := Real.cosh_sq_sub_sinh_sq z
    have B := Real.cosh_pos z
    by_contra N
    have W : Real.cosh z<1 := lt_of_not_ge N
    have V := mul_lt_mul_of_pos_left W B
    nlinarith [sq_nonneg (Real.sinh z)]
  have P₁ : L0s*D*d≤(k*c)/4 := by
    have A := mul_le_mul_of_nonneg_left SC (mul_nonneg (mul_nonneg L0s0 D0) ε0.le)
    have B := mul_le_mul_of_nonneg_right large (mul_nonneg ε0.le (Real.cosh_pos z).le)
    dsimp [d,k]
    nlinarith only [A,B]
  have P₂ : ε*a*c/4≤(k*c)/4 := by
    have A := mul_le_mul_of_nonneg_left cosh1 (mul_nonneg (mul_nonneg ε0.le a0.le) c0.le)
    dsimp [k]
    nlinarith only [A]
  exact (show ε*a*c/4≤(k*c)/2-L0s*D*d from by linarith only [P₁,P₂]).trans M

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_sinh_height_pays_explicit_uniform_margin_on_each_moved_original_unit_state
