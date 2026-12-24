import C30RTod5TheActualFourDimensionalBarrierMeanIsASmoothFunctionOfItsOwnPressureAdmissibleFirstJetR2
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

def c30rTod5NativeBarrierFirstJetOf (G : Cov2) (q : GraphSlopeField) (z : SpaceTimeModel) :
    C30RTod5BarrierFirstJet :=
  let f : SpaceTimeModel→C30RTod5BarrierSlot := fun x=>(G x,q x)
  (f z,fun i=>fderiv ℝ f z (eAxis i))

def c30rTod5SameActualRatioCutMatrix (G M : Cov2) (χ : SpaceTimeModel→ℝ) : Cov2 :=
  fun x=>M x+χ x • (G x-M x)

/-- The actual radial cutoff uses the same native metric and its own model.
Both heights keep the same physical slope in the phase-space input.
The derivative of the cutoff itself is retained, so a joint O(e)
first metric error yields the O(e) error of all four physical jet
directions through the entire ratio annulus. -/
theorem c30rTod5_the_true_ratio_cut_of_the_same_metric_keeps_linear_error_in_every_initial_physical_barrier_jet_slot
    (G M : Cov2) (q : GraphSlopeField) (χ : SpaceTimeModel→ℝ) (z : SpaceTimeModel)
    (a C K : ℝ) (a₀ : 0≤a) (C₀ : 0≤C) (K₀ : 0≤K)
    (Gd : DifferentiableAt ℝ G z) (Md : DifferentiableAt ℝ M z) (qd : DifferentiableAt ℝ q z)
    (χd : DifferentiableAt ℝ χ z) (hc : 0≤χ z) (hc₁ : χ z≤1)
    (χ₁ : ∀ i,|fderiv ℝ χ z (eAxis i)|≤K)
    (g₀ : ‖G z-M z‖≤C*a)
    (g₁ : ∀ i,‖fderiv ℝ G z (eAxis i)-fderiv ℝ M z (eAxis i)‖≤C*a) :
    ‖c30rTod5NativeBarrierFirstJetOf (c30rTod5SameActualRatioCutMatrix G M χ) q z-
      c30rTod5NativeBarrierFirstJetOf M q z‖≤(C*(1+K))*a := by
  let Δ := G-M
  let V := C*a
  let F := c30rTod5SameActualRatioCutMatrix G M χ
  let JG := fderiv ℝ G z
  let JM := fderiv ℝ M z
  let Js := fderiv ℝ q z
  let Jχ := fderiv ℝ χ z
  have V₀ : 0≤V := mul_nonneg C₀ a₀
  have D₀ : HasFDerivAt Δ (JG-JM) z := Gd.hasFDerivAt.sub Md.hasFDerivAt
  have DF : HasFDerivAt F (JM+(χ z • (JG-JM)+(Jχ.smulRight (G z-M z)))) z := by
    have h : F=ᶠ[𝓝 z] M+χ • Δ := Filter.Eventually.of_forall (fun _=>rfl)
    exact (Md.hasFDerivAt.add (χd.hasFDerivAt.smul D₀)).congr_of_eventuallyEq h
  let L₁ : SpaceTimeModel→C30RTod5BarrierSlot := fun x=>(F x,q x)
  let L₂ : SpaceTimeModel→C30RTod5BarrierSlot := fun x=>(M x,q x)
  have D₁ : HasFDerivAt L₁ ((JM+(χ z • (JG-JM)+Jχ.smulRight (G z-M z))).prod Js) z :=
    DF.prodMk qd.hasFDerivAt
  have D₂ : HasFDerivAt L₂ (JM.prod Js) z := Md.hasFDerivAt.prodMk qd.hasFDerivAt
  have I : (C*(1+K))*a=V+K*V := by dsimp only [V]; ring
  have hbound : 0≤V+K*V := add_nonneg V₀ (mul_nonneg K₀ V₀)
  have sm (w : Matrix Ix4 Ix4 ℝ) (W : ‖w‖≤V) : ‖χ z • w‖≤V := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left W hc).trans (mul_le_of_le_one_left V₀ hc₁)
  have Vread : (F z,q z)-(M z,q z)=(χ z • (G z-M z),0) := by
    apply Prod.ext
    · change M z+χ z • (G z-M z)-M z=_
      abel
    · change q z-q z=0
      simp
  have derivBound (i : Ix4) :
      ‖((JM+(χ z • (JG-JM)+(Jχ.smulRight (G z-M z)))).prod Js-(JM.prod Js)) (eAxis i)‖≤V+K*V := by
    let k := eAxis i
    have J : ((JM+(χ z • (JG-JM)+(Jχ.smulRight (G z-M z)))).prod Js-(JM.prod Js)) k=
        (χ z • (JG k-JM k)+(Jχ k) • (G z-M z),0) := by
      apply Prod.ext
      · change JM k+(χ z • (JG k-JM k)+Jχ k • (G z-M z))-JM k=_
        abel
      · change Js k-Js k=0
        simp
    rw [J,Prod.norm_def,norm_zero,max_le_iff]
    refine ⟨(norm_add_le _ _).trans (add_le_add (sm _ (g₁ i)) ?_),hbound⟩
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (χ₁ i) g₀ (norm_nonneg _) K₀
  change ‖(L₁ z,(fun i=>fderiv ℝ L₁ z (eAxis i)))-
      (L₂ z,(fun i=>fderiv ℝ L₂ z (eAxis i)))‖≤_
  rw [D₁.fderiv,D₂.fderiv,I]
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change ‖(F z,q z)-(M z,q z)‖≤V+K*V
    rw [Vread,Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨(sm _ g₀).trans (le_add_of_nonneg_right (mul_nonneg K₀ V₀)),hbound⟩
  · change ‖(fun i=>((JM+(χ z • (JG-JM)+(Jχ.smulRight (G z-M z)))).prod Js) (eAxis i))-
      (fun i=>(JM.prod Js) (eAxis i))‖≤V+K*V
    refine (pi_norm_le_iff_of_nonneg hbound).2 (fun i=>?_ )
    exact derivBound i

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_ratio_cut_of_the_same_metric_keeps_linear_error_in_every_initial_physical_barrier_jet_slot