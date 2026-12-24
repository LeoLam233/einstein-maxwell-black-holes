import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_ABSORPTION_CONSTANT_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_AFFINE_RETURN_R4

/-! The normalized wave of genuinely smooth approximants is estimated
with the same pair of cutoff functions and before its Hessian size is
known. The small final coefficient multiplies the actual Hessian on
the larger physical buffer. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1550000 in
theorem actualGraph_normalized_genuine_smooth_Schauder_absorbs_Hessian
    (α B δ : ℝ) (α₀ : 0<α) (α₁ : α<1) (B₀ : 0≤B) (δ₀ : 0<δ) :
    ∃ D≥0,∃ C≥0,∃ η χ : SpaceModel→ℝ,
      η=ᶠ[𝓝 (0:SpaceModel)] (fun _=>(1:ℝ)) ∧
      (∀ x∉closedBall (0:SpaceModel) 2,χ x=0) ∧
      (∃ L≥0,actualNewtonScalarHolderBound α L χ) ∧
      ∀ (u src : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
        (M G K e : ℝ),0≤M→0≤G→0≤K→0≤e→18*D*e≤1/2→9*e^2<1→
        let O := actualGraphAffineBall (0:SpaceModel) 2
        ContDiffOn ℝ 2 u (ball (0:SpaceModel) 3) →
        (∀ x∈ball (0:SpaceModel) 3,|u x|≤M) →
        (∀ x∈ball (0:SpaceModel) 3,∀ i j,|graphCoreHessian u x i j|≤K) →
        ActualGraphLocalScalarHolderBound O α G src →
        (∀ i j,ActualGraphLocalScalarHolderBound O α B (fun x=>A x i j)) →
        (∀ x∈O,∀ i j,A x i j=A x j i) →
        (∀ x∈O,actualNewtonMatrixContraction A (graphCoreHessian u) x=src x) →
        actualNewtonHolderMatrixBound α e (actualGraphCutSchauderB χ A) →
        ContDiff ℝ 2 (actualGraphWeakCutValue η u) ∧
        actualNewtonHolderMatrixBound α (C*(G+M)+δ*K) (graphCoreHessian (actualGraphWeakCutValue η u)) ∧
        ∀ i j,|graphCoreHessian u 0 i j|≤C*(G+M)+δ*K := by
  obtain ⟨D,S,D₀,S₀,η,χ,ηg,χs,χH,solve⟩ := actualGraph_normalized_fixed_cutoffs_quantitative α α₀ α₁
  obtain ⟨t,t₀,t₁,C,C₀,absorb⟩ := actualGraph_fixed_Schauder_lower_terms_absorb α D S B δ
    α₁ D₀ S₀ B₀ δ₀
  refine ⟨D,D₀,C,C₀,η,χ,ηg,χs,χH,?_⟩
  intro u src A M G K e M₀ G₀ K₀ e₀ ep eqp O uc bu bw gH AH sym eq cut
  let v := fun j=>graphDir (endUnitAxis j) u
  let w := fun i j x=>graphCoreHessian u x i j
  let V := 4*(M/(t*t^α))+6*(K*t^(1-α))
  let U := 2*M+3*V
  have V₀ : 0≤V := by dsimp [V]; positivity
  have U₀ : 0≤U := by dsimp only [U]; positivity
  obtain ⟨uH,vH⟩ := actualGraph_native_normalized_height_and_slope_holder_prices α t M K α₀ α₁.le
    t₀ t₁ M₀ K₀ u uc bu bw
  have co : closedBall (0:SpaceModel) 2⊆ball (0:SpaceModel) 3 := closedBall_subset_ball (by norm_num)
  have oo : (O : Set SpaceModel)⊆ball (0:SpaceModel) 3 := ball_subset_ball (by norm_num)
  have vC (j : Ix3) : ContDiffOn ℝ 1 (v j) (ball (0:SpaceModel) 3) :=
    (uc.fderiv_of_isOpen isOpen_ball (by norm_num : (1:WithTop ENat)+1≤2)).clm_apply contDiffOn_const
  have wC (i j : Ix3) : ContinuousOn (w i j) (ball (0:SpaceModel) 3) :=
    ((vC j).fderiv_of_isOpen isOpen_ball (by norm_num : (0:WithTop ENat)+1≤1)).continuousOn.clm_apply continuousOn_const
  have uI := actualGraph_local_measured_L2_from_true_closedBall_bound 0 2 M u (uc.continuousOn.mono co)
    (fun x hx=>bu x (co hx))
  have vI (j : Ix3) :
      MemLp (v j) 2 ((volume : Measure SpaceModel).restrict O) := by
    have Vh := actualGraph_classical_slope_full_holder_from_original_sup 0 2 3 t α M K t₀
      (by linarith only [t₁]) (by linarith only [t₁]) α₀ α₁.le M₀ K₀ u uc bu bw j
    exact actualGraph_local_measured_L2_from_true_closedBall_bound 0 2 V (v j)
      ((vC j).continuousOn.mono co) Vh.1
  have wI (i j : Ix3) :
      MemLp (w i j) 2 ((volume : Measure SpaceModel).restrict O) :=
    actualGraph_local_measured_L2_from_true_closedBall_bound 0 2 K (w i j) ((wC i j).mono co)
      (fun x hx=>bw x (co hx) i j)
  have read (f : SpaceModel→ℝ) (h : ContDiffOn ℝ 1 f O) (i : Ix3) :
      TestedWeakDerivative volume O (endUnitAxis i) f (graphDir (endUnitAxis i) f) := by
    intro φ hφ
    have Z := actualGraph_integrate_smooth_flux_on_test O (endUnitAxis i) f φ hφ h
    change (∫ x,φ x*chartDirectional (endUnitAxis i) f x)=_
    linarith only [Z]
  have ru (j : Ix3) : TestedWeakDerivative volume O (endUnitAxis j) u (v j) :=
    read u ((uc.of_le (by norm_num : (1:WithTop ENat)≤2)).mono oo) j
  have rv (i j : Ix3) : TestedWeakDerivative volume O (endUnitAxis i) (v j) (w i j) :=
    read (v j) ((vC j).mono oo) i
  have eq' : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict O,
      actualNewtonMatrixContraction A (fun y i j=>w i j y) x=src x :=
    (ae_restrict_mem O.isOpen.measurableSet).mono (fun x hx=>eq x hx)
  have H := solve u src v w A U G V B e U₀ G₀ V₀ B₀ e₀ ep eqp sym uH gH vH AH uI vI wI ru rv eq' cut
  have b := absorb M G K M₀ G₀ K₀
  let W := actualGraphWeakCutValue η u
  have Wg : W=ᶠ[𝓝 (0:SpaceModel)]u := ηg.mono (fun x hx=>by
    change η x*u x=u x
    rw [hx,one_mul])
  refine ⟨H.1,⟨fun x i j=>(H.2.1 x i j).trans b,fun x y i j=>(H.2.2 x y i j).trans
    (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg (norm_nonneg _) _))⟩,?_⟩
  intro i j
  rw [←actualGraph_classical_Hessian_germ_congr W u 0 Wg i j]
  exact (H.2.1 0 i j).trans b

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_normalized_genuine_smooth_Schauder_absorbs_Hessian
