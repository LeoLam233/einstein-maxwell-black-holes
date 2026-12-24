import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_ROUGH_WEAK_INPUT_R3
import TOD4_SCHAUDER_ACTUAL_HESSIAN_L2_ENERGY_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_TRANSFER_R2
import integration_tod3.SpinActualWeakDerivative

/-! Specialized horizon shortcut: a true signed weak derivative
accepts C¹ compact tests in a smaller box. The actual rough
weak theorem already paid for this; no new density axiom. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_actual_tested_derivative_C1_compact
    (z : SpaceModel) (r R : ℝ) (hr : r<R) (u w : SpaceModel→ℝ) (i : Ix3)
    (uI : IntegrableOn u (closedBall z R) volume)
    (wI : IntegrableOn w (closedBall z R) volume)
    (weak : TestedWeakDerivative volume ⟨ball z R,isOpen_ball⟩ (endUnitAxis i) u w)
    (p : SpaceModel→ℝ) (pC : ContDiff ℝ 1 p) (pK : HasCompactSupport p)
    (supp : tsupport p⊆closedBall z r) :
    (∫ x,p x*w x)=-(∫ x,chartDirectional (endUnitAxis i) p x*u x) := by
  let F := fun x (j : Ix3)=>if j=i then u x else 0
  have fI (j : Ix3) : IntegrableOn (fun x=>F x j) (closedBall z R) volume := by
    by_cases hj : j=i
    · simpa only [F,hj,ite_true] using uI
    · simp only [F,hj,ite_false]
      change Integrable (0:SpaceModel→ℝ) ((volume : Measure SpaceModel).restrict (closedBall z R))
      exact integrable_zero _ _ _
  have read (ψ : SpaceModel→ℝ) (x : SpaceModel) :
      stationaryGraphWeakIntegrand F w ψ x=chartDirectional (endUnitAxis i) ψ x*u x+ψ x*w x := by
    unfold stationaryGraphWeakIntegrand
    rw [Finset.sum_eq_single i]
    · simp only [F,ite_eq_left rfl,chartDirectional]
      ring
    · intro j _ hj
      simp only [F,ite_eq_right hj,zero_mul]
    · simp
  have E (ψ : SpaceModel→ℝ) (ψC : ContDiff ℝ ∞ ψ) (ψs : tsupport ψ⊆ball z R) :
      (∫ x,stationaryGraphWeakIntegrand F w ψ x)=0 := by
    have ψt : SmoothLocalTest ⟨ball z R,isOpen_ball⟩ ψ :=
      ⟨ψC,(isCompact_closedBall z R).of_isClosed_subset isClosed_closure
        (ψs.trans ball_subset_closedBall),ψs⟩
    have A : Integrable (fun x=>chartDirectional (endUnitAxis i) ψ x*u x) :=
      (ψt.directional _).integrable_mul (uI.mono_set ball_subset_closedBall).locallyIntegrableOn
    have B : Integrable (fun x=>ψ x*w x) :=
      ψt.integrable_mul (wI.mono_set ball_subset_closedBall).locallyIntegrableOn
    simp_rw [read]
    rw [integral_add A B,weak ψ ψt,add_neg_cancel]
  obtain ⟨L,hL⟩ := graphActual_compactSmooth_global_lipschitz p pC pK
  have Rr := (actualGraph_compact_weak_rough_input F w z r R hr fI wI E p L hL supp).2
  have hp : tsupport p⊆ball z R := supp.trans (closedBall_subset_ball hr)
  have iP (q : SpaceModel→ℝ) (qI : IntegrableOn q (closedBall z R) volume)
      (p' : SpaceModel→ℝ) (pc : Continuous p') (pk : HasCompactSupport p')
      (s : tsupport p'⊆ball z R) : Integrable (fun x=>p' x*q x) volume := by
    let K := closedBall z R
    let Q := K.indicator q
    have I : Integrable Q volume := (integrable_indicator_iff measurableSet_closedBall).2 qI
    obtain ⟨B,hB,b⟩ := actualGraph_compact_smooth_real_bound p' pc pk
    have J : Integrable (p'*Q) volume := by
      apply (I.abs.const_mul B).mono' (pc.aestronglyMeasurable.mul I.aestronglyMeasurable)
      exact Eventually.of_forall (fun x=>by
        change ‖p' x*Q x‖≤B*|Q x|
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (b x) (abs_nonneg _))
    apply J.congr
    apply Eventually.of_forall
    intro x
    change p' x*Q x=p' x*q x
    by_cases hx : x∈K
    · rw [show Q x=q x from indicator_of_mem hx _]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (ball_subset_closedBall (s h))),zero_mul,zero_mul]
  have dh : tsupport (chartDirectional (endUnitAxis i) p)⊆ball z R := by
    apply (show tsupport (chartDirectional (endUnitAxis i) p)⊆tsupport p from ?_).trans hp
    apply closure_minimal _ (isClosed_tsupport p)
    intro x hx
    by_contra h
    exact hx (by rw [chartDirectional,fderiv_of_notMem_tsupport ℝ h]; rfl)
  have di : Integrable (fun x=>chartDirectional (endUnitAxis i) p x*u x) :=
    iP u uI _ (((pC.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous)
      (pK.fderiv_apply ℝ _) dh
  have pi : Integrable (fun x=>p x*w x) := iP w wI _ pC.continuous pK hp
  simp_rw [read] at Rr
  rw [integral_add di pi] at Rr
  linarith only [Rr]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_tested_derivative_C1_compact
