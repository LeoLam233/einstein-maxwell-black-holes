import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_CUTOFF_RECEIPT
import TOD4_GRAPH_APPENDIX_ACTUAL_SAME_NONDIVERGENCE

/-! The actual nonlinear chain on an inner chart, with no auxiliary
pointwise Hessian: restrict the chain of the compactly localized jet,
then use its exact same original value, slope and weak Hessian on the entire
open plateau. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_same_tested_weakDerivative_congrOn
    (Ω : Opens SpaceModel) (v : SpaceModel) {f₁ f₂ g₁ g₂ : SpaceModel→ℝ}
    (ef : EqOn f₁ f₂ Ω) (eg : EqOn g₁ g₂ Ω)
    (h : TestedWeakDerivative volume Ω v f₁ g₁) :
    TestedWeakDerivative volume Ω v f₂ g₂ := by
  intro φ q
  have read (a b ζ : SpaceModel→ℝ) (e : EqOn a b Ω) (s : SmoothLocalTest Ω ζ) :
      (∫ x,ζ x*a x)=(∫ x,ζ x*b x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈Ω
    · rw [e hx]
    · have hzero : ζ x=0 := image_eq_zero_of_notMem_tsupport (fun hmem=>hx (s.2.2 hmem))
      rw [hzero,zero_mul,zero_mul]
  rw [←read g₁ g₂ φ eg q,←read f₁ f₂ _ ef (q.directional v)]
  exact h φ q

set_option maxHeartbeats 1150000 in
theorem actualGraph_same_local_Hessian_produces_nonlinear_chain
    (Ω Ξ : Opens SpaceModel) [IsFiniteMeasure ((volume : Measure SpaceModel).restrict Ω)]
    (hfin : (volume : Measure SpaceModel) Ξ<⊤)
    (η u : SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ)
    (hη : SmoothLocalTest Ω η) (uC : Continuous u)
    (plateau : ∀ x∈Ξ,η=ᶠ[𝓝 x] (fun _=>(1:ℝ)))
    (α B : ℝ) (α₀ : 0<α) (α₁ : α≤1) (B₀ : 0≤B)
    (uH : ActualGraphLocalScalarHolderBound Ω α B u)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound Ω α B (fun x=>fderiv ℝ u x (endUnitAxis j)))
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict Ω))
    (iv : ∀ j,MemLp (fun x=>fderiv ℝ u x (endUnitAxis j)) 2 ((volume : Measure SpaceModel).restrict Ω))
    (iw : ∀ i j,MemLp (W i j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (du : ∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (fun x=>fderiv ℝ u x (endUnitAxis j)))
    (dw : ∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (fun x=>fderiv ℝ u x (endUnitAxis j)) (W i j))
    (F : ActualGraphFullJet→ℝ) (O : Set ActualGraphFullJet) (oO : IsOpen O)
    (J₀ : ActualGraphFullJet) (r : ℝ) (hr : 0<r) (ko : closedBall J₀ r⊆O)
    (fC : ContDiffOn ℝ 2 F O) (inside : ∀ x∈Ξ,actualGraphFullJetDisplay u x∈closedBall J₀ (r/2)) :
    ∀ i,TestedWeakDerivative volume Ξ (endUnitAxis i) (F∘actualGraphFullJetDisplay u)
      (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay u)
        (fun j x=>fderiv ℝ u x (endUnitAxis j)) W i) ∧
      MemLp (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay u)
        (fun j x=>fderiv ℝ u x (endUnitAxis j)) W i) 2 ((volume : Measure SpaceModel).restrict Ξ) := by
  let v : Ix3→SpaceModel→ℝ := fun j x=>fderiv ℝ u x (endUnitAxis j)
  let U := actualGraphWeakCutValue η u
  let V := actualGraphWeakCutGradient η u v
  let w := actualGraphWeakCutHessian η u v W
  obtain ⟨⟨cu,Cu⟩,iU,iV,iW,iW₂,dU,dV,C,C₀,hU,hV⟩ :=
    actualGraph_same_cutoff_compact_C1H2_for_chain Ω η u v W hη uC α B α₀ α₁ B₀ uH vH iu iv iw du dw
  have eqv (x : SpaceModel) (hx : x∈Ξ) (j : Ix3) :
      V j x=fderiv ℝ U x (endUnitAxis j) := by
    obtain ⟨eU,eV,_⟩ := actualGraph_cutoff_plateau_same_value_slopes_Hessian η u v W x (plateau x hx)
    change actualGraphWeakCutGradient η u v j x=fderiv ℝ (actualGraphWeakCutValue η u) x (endUnitAxis j)
    rw [eV j,eU.fderiv_eq]
  have eqJ (x : SpaceModel) (hx : x∈Ξ) :
      actualGraphFullJetDisplay U x=actualGraphFullJetDisplay u x :=
    actualGraph_cutoff_plateau_reads_same_true_display η u x (plateau x hx)
  have rU : ∀ x∈Ξ,actualGraphFullJetDisplay U x∈closedBall J₀ (r/2) := by
    intro x hx
    rw [eqJ x hx]
    exact inside x hx
  have Q := actualGraph_same_compact_weak_Hessian_produces_nonlinear_chain Ξ hfin F O oO J₀ r hr ko
    fC U V w cu Cu iU iV iW iW₂ dU dV α C α₀ C₀ hU hV eqv rU
  intro i
  have eF : EqOn (F∘actualGraphFullJetDisplay U) (F∘actualGraphFullJetDisplay u) Ξ :=
    fun x hx=>congrArg F (eqJ x hx)
  have eR : EqOn (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay U)
      (fun j x=>fderiv ℝ U x (endUnitAxis j)) w i)
      (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay u) v W i) Ξ := by
    intro x hx
    obtain ⟨eU,_,eW⟩ := actualGraph_cutoff_plateau_same_value_slopes_Hessian η u v W x (plateau x hx)
    simp only [actualGraphNonlinearRowDerivative,eqJ x hx,U,eU.fderiv_eq,w,eW,v]
  have weak := And.left (Q i)
  have M : MemLp (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay U)
      (fun j x=>fderiv ℝ U x (endUnitAxis j)) w i) 2 ((volume : Measure SpaceModel).restrict Ξ) :=
    And.right (Q i)
  have e : actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay U)
      (fun j x=>fderiv ℝ U x (endUnitAxis j)) w i =ᵐ[(volume : Measure SpaceModel).restrict Ξ]
      actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay u) v W i :=
    (ae_restrict_mem Ξ.isOpen.measurableSet).mono (fun _ hx=>eR hx)
  refine And.intro (actualGraph_same_tested_weakDerivative_congrOn Ξ _ eF eR weak) ?_
  change eLpNorm _ _ _ < ⊤
  rw [←eLpNorm_congr_ae e]
  exact M

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tested_weakDerivative_congrOn
#print axioms EMClassification.Tod4.actualGraph_same_local_Hessian_produces_nonlinear_chain
