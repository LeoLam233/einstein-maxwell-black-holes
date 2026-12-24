import TOD4_GRAPH_APPENDIX_ACTUAL_CANONICAL_H1_CHAIN_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_L2_JETS_R2
import TOD4_SCHAUDER_ACTUAL_CUTOFF_WEAK_HESSIAN
import TOD4_SCHAUDER_ACTUAL_HOLDER_SOURCE_UNIFORM_LINEAR_R3

/-! A real compact localization for the nonlinear graph chain:
on the entire plateau the cutoff maintains the same graph,
its original first jet, and all nine tested Hessian slots. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_cutoff_plateau_same_value_slopes_Hessian
    (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (x : SpaceModel) (P : η=ᶠ[𝓝 x] (fun _=>(1:ℝ))) :
    (actualGraphWeakCutValue η u=ᶠ[𝓝 x] u) ∧
    (∀ j,actualGraphWeakCutGradient η u v j x=v j x) ∧
    ∀ i j,actualGraphWeakCutHessian η u v w i j x=w i j x := by
  have p := P.self_of_nhds
  have d (j : Ix3) : chartDirectional (endUnitAxis j) η=ᶠ[𝓝 x] fun _=>(0:ℝ) := by
    filter_upwards [P.eventuallyEq_nhds] with y hy
    change fderiv ℝ η y (endUnitAxis j)=0
    rw [hy.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) y).fderiv]
    rfl
  have e (j : Ix3) : chartDirectional (endUnitAxis j) η x=0 := (d j).self_of_nhds
  have dd (i j : Ix3) :
      chartDirectional (endUnitAxis i) (chartDirectional (endUnitAxis j) η) x=0 := by
    change fderiv ℝ (chartDirectional (endUnitAxis j) η) x (endUnitAxis i)=0
    rw [(d j).fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv]
    rfl
  refine ⟨P.mono (fun y hy=>by unfold actualGraphWeakCutValue; rw [hy,one_mul]),?_,?_⟩
  · intro j
    simp only [actualGraphWeakCutGradient,p,e,one_mul,zero_mul,add_zero]
  · intro i j
    simp only [actualGraphWeakCutHessian,p,e,dd,one_mul,zero_mul,add_zero]

theorem actualGraph_cutoff_plateau_reads_same_true_display
    (η u : SpaceModel→ℝ) (x : SpaceModel) (P : η=ᶠ[𝓝 x] (fun _=>(1:ℝ))) :
    actualGraphFullJetDisplay (actualGraphWeakCutValue η u) x=actualGraphFullJetDisplay u x := by
  have H : actualGraphWeakCutValue η u=ᶠ[𝓝 x] u :=
    P.mono (fun y hy=>by unfold actualGraphWeakCutValue; rw [hy,one_mul])
  unfold actualGraphFullJetDisplay
  rw [H.self_of_nhds,H.fderiv_eq]

set_option maxHeartbeats 1150000 in
theorem actualGraph_same_cutoff_compact_C1H2_for_chain
    (Ω : Opens SpaceModel) [IsFiniteMeasure ((volume : Measure SpaceModel).restrict Ω)]
    (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (hη : SmoothLocalTest Ω η) (uC : Continuous u) (α B : ℝ)
    (α₀ : 0<α) (α₁ : α≤1) (B₀ : 0≤B)
    (uH : ActualGraphLocalScalarHolderBound Ω α B u)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound Ω α B (v j))
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict Ω))
    (iv : ∀ j,MemLp (v j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (iw : ∀ i j,MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict Ω))
    (du : ∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j))
    (dv : ∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (w i j)) :
    let U := actualGraphWeakCutValue η u
    let V := actualGraphWeakCutGradient η u v
    let W := actualGraphWeakCutHessian η u v w
    (HasCompactSupport U ∧ Continuous U) ∧
    Integrable U volume ∧ (∀ j,Integrable (V j) volume) ∧
    (∀ i j,Integrable (W i j) volume) ∧
    (∀ i j,Integrable (fun x=>(W i j x)^2) volume) ∧
    (∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) U (V j)) ∧
    (∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (V j) (W i j)) ∧
    ∃ C≥0,(∀ x y,|U x-U y|≤C*‖x-y‖^α) ∧
      ∀ j x y,|V j x-V j y|≤C*‖x-y‖^α := by
  intro U V W
  have I (a : SpaceModel→ℝ) (h : MemLp a 2 ((volume : Measure SpaceModel).restrict Ω)) :
      LocallyIntegrableOn a Ω volume :=
    (show IntegrableOn a Ω volume from h.integrable (by norm_num : (1:ℝ≥0∞)≤2)).locallyIntegrableOn
  obtain ⟨mu,mv,mw⟩ := actualGraph_cutoff_value_gradient_Hessian_all_L2 Ω η u v w hη iu iv iw
  obtain ⟨qU,qV,qW⟩ := actualGraph_exact_cutoff_weak_jets Ω η u v w hη
    (I u iu) (fun j=>I _ (iv j)) (fun i j=>I _ (iw i j)) du dv
  have H₂ (i j : Ix3) : Integrable (fun x=>(W i j x)^2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm (mw i j).aestronglyMeasurable).1 (mw i j)
  refine ⟨⟨hη.2.1.mul_right,hη.1.continuous.mul uC⟩,qU,fun j=>(qV j).1,fun i j=>(qW i j).1,
    H₂,fun j=>(qV j).2,fun i j=>(qW i j).2,?_⟩
  obtain ⟨⟨Bη,Bη₀,BηH⟩,D,_⟩ := actualGraph_same_cutoff_three_differential_prices η hη.1 hη.2.1 α α₀ α₁
  have off (a : SpaceModel→ℝ) (q : SmoothLocalTest Ω a) :
      ∀ x∉Ω,a x=0 := fun x hx=>image_eq_zero_of_notMem_tsupport (fun hy=>hx (q.2.2 hy))
  obtain ⟨K,K₀,KH⟩ := actualGraph_cut_local_scalarHolder_exists_price Ω α Bη B Bη₀ B₀
    η u (off η hη) BηH uH
  have Vh (j : Ix3) : ∃ C≥0,actualNewtonScalarHolderBound α C (V j) := by
    obtain ⟨Kj,Kj₀,KjH⟩ := D j
    obtain ⟨A,A₀,Ah⟩ := actualGraph_cut_local_scalarHolder_exists_price Ω α Bη B Bη₀ B₀ η (v j)
      (off η hη) BηH (vH j)
    obtain ⟨T,T₀,Th⟩ := actualGraph_cut_local_scalarHolder_exists_price Ω α Kj B Kj₀ B₀
      (graphDir (endUnitAxis j) η) u (off _ (hη.directional (endUnitAxis j))) KjH uH
    exact ⟨A+T,add_nonneg A₀ T₀,actualNewton_scalar_Holder_add _ _ α _ _ Ah Th⟩
  choose C C₀ CH using Vh
  let S := ∑ j : Ix3,C j
  have S₀ : 0≤S := Finset.sum_nonneg (fun j _=>C₀ j)
  refine ⟨K+S,add_nonneg K₀ S₀,fun x y=>(KH.2 x y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right S₀) (Real.rpow_nonneg (norm_nonneg _) _)),?_⟩
  intro j x y
  have c : C j≤S := Finset.single_le_sum (fun k _=>C₀ k) (Finset.mem_univ j)
  exact ((CH j).2 x y).trans (mul_le_mul_of_nonneg_right (c.trans (le_add_of_nonneg_left K₀))
    (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_cutoff_plateau_same_value_slopes_Hessian
#print axioms EMClassification.Tod4.actualGraph_cutoff_plateau_reads_same_true_display
#print axioms EMClassification.Tod4.actualGraph_same_cutoff_compact_C1H2_for_chain
