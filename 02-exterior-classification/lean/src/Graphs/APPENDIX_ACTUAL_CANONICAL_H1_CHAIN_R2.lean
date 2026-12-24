import TOD4_GRAPH_APPENDIX_ACTUAL_SAME_MIXED_APPROXIMATION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPLETE_H1_CHAIN_R6
import TOD4_GRAPH_APPENDIX_ACTUAL_COMMON_JET_PREFIX_R2
import TOD4_SCHAUDER_ACTUAL_NEWTON_MASS

/-! Produce the nonlinear local weak chain from the *one*
compact H² and C¹,α approximation of the original field.
The compact jet range is enforced by removing one finite
common prefix before the scalar equation is tested. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1900000 in
theorem actualGraph_same_compact_weak_Hessian_produces_nonlinear_chain
    (Ω : Opens SpaceModel) (hfin : (volume : Measure SpaceModel) Ω<⊤)
    (F : ActualGraphFullJet→ℝ) (O : Set ActualGraphFullJet) (oO : IsOpen O)
    (J₀ : ActualGraphFullJet) (r : ℝ) (hr : 0<r) (ko : closedBall J₀ r⊆O)
    (fC : ContDiffOn ℝ 2 F O)
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (uc : HasCompactSupport u) (uC : Continuous u)
    (ui : Integrable u volume) (vi : ∀ j,Integrable (v j) volume)
    (wi : ∀ i j,Integrable (w i j) volume)
    (w₂ : ∀ i j,Integrable (fun x=>(w i j x)^2) volume)
    (uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j))
    (α C : ℝ) (hα : 0<α) (hC : 0≤C)
    (uH : ∀ x y,|u x-u y|≤C*‖x-y‖^α)
    (vH : ∀ j x y,|v j x-v j y|≤C*‖x-y‖^α)
    (readV : ∀ x∈Ω,∀ j,v j x=fderiv ℝ u x (endUnitAxis j))
    (inside : ∀ x∈Ω,actualGraphFullJetDisplay u x∈closedBall J₀ (r/2)) :
    ∀ i,TestedWeakDerivative volume Ω (endUnitAxis i) (F∘actualGraphFullJetDisplay u)
      (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay u)
        (fun j x=>fderiv ℝ u x (endUnitAxis j)) w i) ∧
      MemLp (actualGraphNonlinearRowDerivative F (actualGraphFullJetDisplay u)
        (fun j x=>fderiv ℝ u x (endUnitAxis j)) w i) 2 ((volume : Measure SpaceModel).restrict Ω) := by
  let V := fun j x=>fderiv ℝ u x (endUnitAxis j)
  let U := fun n=>realMollification volume ((actualGraphShrinkingKernel n).normed volume) u
  let D := fun n j x=>graphDir (endUnitAxis j) (U n) x
  let J := fun n=>actualGraphFullJetDisplay (U n)
  let ζ := (Ω : Set SpaceModel)
  let μ := (volume : Measure SpaceModel).restrict Ω
  have E := actualGraph_same_mollifiers_uniform_first_jet_strong_Hessian u v w uc ui vi wi w₂
    uv vw α C hα hC uH vH
  rcases E with ⟨sU,lU,lD,lW⟩
  have H (j : Ix3) : TendstoUniformlyOn (fun n=>D n j) (V j) atTop ζ := by
    have T : TendstoUniformlyOn (fun n=>D n j) (v j) atTop ζ := (lD j).tendstoUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff] at T ⊢
    intro ε hε
    filter_upwards [T ε hε] with n hn x hx
    have e : V j x=v j x := (readV x hx j).symm
    rw [e]
    exact hn x hx
  have q : TendstoUniformlyOn J (actualGraphFullJetDisplay u) atTop ζ := by
    have Q := actualGraph_same_jet_uniformOn U D u V ζ lU.tendstoUniformlyOn H
    change TendstoUniformlyOn (fun n=>actualGraphJetWithSlopes (U n)
      (fun i x=>fderiv ℝ (U n) x (endUnitAxis i)))
      (actualGraphJetWithSlopes u (fun i x=>fderiv ℝ u x (endUnitAxis i))) atTop ζ at Q
    simpa only [J,actualGraphJet_original_slope_slots] using Q
  obtain ⟨N,jRange⟩ := actualGraph_eventual_compact_same_jet_ball J (actualGraphFullJetDisplay u) ζ J₀ r hr inside q
  let U' := fun n=>U (n+N)
  have q' : TendstoUniformlyOn (fun n=>actualGraphFullJetDisplay (U' n)) (actualGraphFullJetDisplay u) atTop ζ :=
    actualGraph_uniformOn_discard_same_finite_prefix q N
  have wI (i j : Ix3) : MemLp (w i j) 2 volume :=
    actualGraph_memLp_two_of_integrable_square _ (wi i j).aestronglyMeasurable (w₂ i j)
  have sI (n : ℕ) (i j : Ix3) : MemLp (fun x=>graphCoreHessian (U n) x i j) 2 volume :=
    actualGraph_compact_continuous_memLp_two _
      (graphCoreHessian_smooth _ (sU n).1 i j).continuous (graphCoreHessian_compact _ (sU n).2 i j)
  have L (i j : Ix3) : ActualGraphScalarL2Trajectory μ
      (fun n x=>graphCoreHessian (U' n) x i j) (w i j) := by
    refine ⟨fun n=>(sI (n+N) i j).mono_measure Measure.restrict_le_self,(wI i j).mono_measure Measure.restrict_le_self,?_⟩
    let f := fun n x=>(graphCoreHessian (U' n) x i j-w i j x)^2
    have l := (lW i j).comp (actualGraph_atTop_discard_finite_prefix N)
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>sq_nonneg _)) _ l
    intro n
    have d : MemLp (fun x=>graphCoreHessian (U' n) x i j-w i j x) 2 volume :=
      (sI (n+N) i j).sub (wI i j)
    have dI : Integrable (f n) volume := by
      simpa only [f,Real.norm_eq_abs,sq_abs] using
        (memLp_two_iff_integrable_sq_norm d.aestronglyMeasurable).1 d
    have I := setIntegral_mono_set dI.integrableOn (Eventually.of_forall (fun x=>sq_nonneg
      (graphCoreHessian (U' n) x i j-w i j x))) (Eventually.of_forall (fun (x : SpaceModel) (_ : x∈ζ)=>mem_univ x))
    simpa only [setIntegral_univ,U',Function.comp_apply] using I
  intro i
  exact actualGraph_same_weak_chain_on_compact_jet Ω hfin F O (closedBall J₀ r) oO
    (isCompact_closedBall _ _) ko fC u uC U' (fun n=>(sU (n+N)).1) w i jRange
    (fun x hx=>closedBall_subset_closedBall (half_le_self hr.le) (inside x hx)) q' (L i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_compact_weak_Hessian_produces_nonlinear_chain
