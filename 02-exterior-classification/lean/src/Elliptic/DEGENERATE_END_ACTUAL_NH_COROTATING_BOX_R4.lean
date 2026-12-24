import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3

/-! The co-rotating change is the actual differentiable
map (t,x,θ)↦(t−1/x,x,Φ_W(−log x,θ)); its Jacobian is not a
formal substitution. The input is the original angular flow's
actual joint derivative in a chosen local sphere chart. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualNHCorotatingBox (Φ : ℝ×E→E) (p : actualNHSpacetimePhase E) : actualNHSpacetimePhase E :=
  (p.1-1/p.2.1,p.2.1,Φ (-Real.log p.2.1,p.2.2))

theorem actualNH_corotating_box_actual_fderiv
    (Φ : ℝ×E→E) (p : actualNHSpacetimePhase E) (X : 0<p.2.1)
    (F : ℝ×E→L[ℝ]E) (D : HasFDerivAt Φ F (-Real.log p.2.1,p.2.2))
    (C : E→L[ℝ]E) (W : E)
    (dt : F (1,0)=W) (dy : ∀ w,F (0,w)=C w) (u : actualNHSpacetimePhase E) :
    fderiv ℝ (actualNHCorotatingBox Φ) p u=
      (u.1+u.2.1/p.2.1^2,u.2.1,C u.2.2-(u.2.1/p.2.1) • W) := by
  let P := ContinuousLinearMap.fst ℝ ℝ (ℝ×E)
  let Q := (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  let S := (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  let a := (p.2.1^2)⁻¹
  let b := -(p.2.1)⁻¹
  have R := actualNH_true_radius_time_map_scalar_derivatives p.2.1 X
  have h₁ : HasFDerivAt (fun q : actualNHSpacetimePhase E=>q.1-1/q.2.1) (P+a • Q) p := by
    have g := P.hasFDerivAt.add (R.1.comp_hasFDerivAt p Q.hasFDerivAt)
    have eq : ((P : actualNHSpacetimePhase E→ℝ) + ((fun y : ℝ=>-(1/y))∘Q))=
        (fun q : actualNHSpacetimePhase E=>q.1-1/q.2.1) := by
      funext q
      change q.1 + -(1/q.2.1)=q.1-1/q.2.1
      rw [sub_eq_add_neg]
    rw [eq] at g
    simpa only [a,one_div] using g
  have h₂ : HasFDerivAt (fun q : actualNHSpacetimePhase E=> (-Real.log q.2.1,q.2.2))
      ((b • Q).prod S) p := by
    have g := (R.2.comp_hasFDerivAt p Q.hasFDerivAt).prodMk S.hasFDerivAt
    have e : (fun q : actualNHSpacetimePhase E=>(-Real.log (Q q),S q))=
        (fun q : actualNHSpacetimePhase E=>(-Real.log q.2.1,q.2.2)) := rfl
    simp only [Function.comp_apply] at g
    rw [e] at g
    simpa only [b,one_div] using g
  have h₃ : HasFDerivAt (actualNHCorotatingBox Φ) ((P+a • Q).prod (Q.prod (F.comp ((b • Q).prod S)))) p := by
    have h := D.comp p h₂
    exact h₁.prodMk (Q.hasFDerivAt.prodMk h)
  rw [h₃.fderiv]
  have F' (t : ℝ) (w : E) : F (t,w)=t • W+C w := by
    have J : (t,w)=t • ((1,0):ℝ×E)+(0,w) := by
      apply Prod.ext
      · simp
      · simp
    rw [J,map_add,map_smul,dt,dy]
  change (u.1+a*u.2.1,u.2.1,F (b*u.2.1,u.2.2))=_
  rw [F']
  apply Prod.ext
  · change u.1+a*u.2.1=u.1+u.2.1/p.2.1^2
    dsimp only [a]
    ring
  · apply Prod.ext
    · rfl
    · change (b*u.2.1) • W+C u.2.2=C u.2.2-(u.2.1/p.2.1) • W
      have e : b*u.2.1= -(u.2.1/p.2.1) := by dsimp only [b];ring
      rw [e,neg_smul,sub_eq_add_neg,add_comm]

theorem actualNH_same_coRotating_physical_pull_from_Frechet
    (Φ : ℝ×E→E) (p : actualNHSpacetimePhase E) (X : 0<p.2.1)
    (F : ℝ×E→L[ℝ]E) (D : HasFDerivAt Φ F (-Real.log p.2.1,p.2.2))
    (C : E→L[ℝ]E) (W U : E)
    (dt : F (1,0)=W) (dy : ∀ w,F (0,w)=C w) (CW : C U=W)
    (γ θ : E→L[ℝ]E→L[ℝ]ℝ) (Γ : ℝ) (iso : ∀ a b,γ (C a) (C b)=θ a b)
    (u v : actualNHSpacetimePhase E) :
    actualNHSameOneNormalizedModel γ Γ p.2.1 W
      (fderiv ℝ (actualNHCorotatingBox Φ) p u) (fderiv ℝ (actualNHCorotatingBox Φ) p v)=
      actualNHDegenerateStaticTimeModel θ Γ p.2.1 U u v := by
  rw [actualNH_corotating_box_actual_fderiv Φ p X F D C W dt dy u,
    actualNH_corotating_box_actual_fderiv Φ p X F D C W dt dy v]
  exact actualNH_cancels_both_radial_parts_in_the_same_corotating_change γ θ Γ p.2.1 X.ne'
    W U C CW iso u v

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_corotating_box_actual_fderiv
#print axioms EMClassification.Tod4.actualNH_same_coRotating_physical_pull_from_Frechet
