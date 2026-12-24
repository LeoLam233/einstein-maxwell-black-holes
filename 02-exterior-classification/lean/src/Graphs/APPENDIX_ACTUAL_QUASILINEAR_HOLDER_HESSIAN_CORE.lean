import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_LOCAL_CHAIN_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_HOLDER_SOURCE_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_LOCAL_L2
import TOD4_SCHAUDER_ACTUAL_ORIGINAL_SAME_HOLDER_HESSIAN_R6

/-! Feed the smooth original nonlinear divergence equation, not a
preferred linear surrogate, to the native Schauder estimate. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1600000 in
theorem actualGraph_same_material_nonlinear_Holder_Hessian
    (z : SpaceModel) (R r α B : ℝ) (hr : 0<r) (rR : r<R) (hr₁ : r≤1/2)
    (α₀ : 0<α) (α₁ : α<1) (B₀ : 0≤B)
    (u : SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ)
    (uC : Continuous u)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (O : Set ActualGraphFullJet) (oO : IsOpen O)
    (J₀ : ActualGraphFullJet) (d : ℝ) (hd : 0<d) (ko : closedBall J₀ d⊆O)
    (fC : ∀ i,ContDiffOn ℝ 2 (F i) O) (gC : ContDiffOn ℝ 1 G O) :
    let Ω := actualGraphAffineBall z R
    let U := actualGraphAffineBall z r
    let v := fun j x=>fderiv ℝ u x (endUnitAxis j)
    let J := actualGraphFullJetDisplay u
    let μ := (volume : Measure SpaceModel).restrict Ω
    (∀ x∈closedBall z r,J x∈closedBall J₀ (d/2)) →
    ContinuousOn J (closedBall z r) →
    ActualGraphLocalScalarHolderBound Ω α B u →
    (∀ j,ActualGraphLocalScalarHolderBound Ω α B (v j)) →
    MemLp u 2 μ → (∀ j,MemLp (v j) 2 μ) → (∀ i j,MemLp (W i j) 2 μ) →
    (∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j)) →
    (∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (W i j)) →
    (∀ x∈U,∀ i j,actualGraphJetLeadingMatrix F J x i j=actualGraphJetLeadingMatrix F J x j i) →
    (∀ x∈U,∀ q : Tangent,q≠0→0<spinPhysicalQuadratic (actualGraphJetLeadingMatrix F J x) q) →
    (∀ φ : SpaceModel→ℝ,SmoothLocalTest U φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (J y)) (G∘J) φ x)=0) →
    ∃ ρ>0,∃ C≥0,ContDiffOn ℝ 2 u (ball z ρ) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C (fun x=>graphCoreHessian u x i j) := by
  intro Ω U v J μ jSmall jC uH vH iu iv iw du dw sym pos weak
  let K := closedBall z r
  let A := actualGraphJetLeadingMatrix F J
  let g := actualGraphJetNondivergenceSource F G J v
  let ν := (volume : Measure SpaceModel).restrict U
  let _ : IsFiniteMeasure μ := actualGraph_ball_has_finite_native_restriction z R
  let _ : IsFiniteMeasure ν := actualGraph_ball_has_finite_native_restriction z r
  let b : ContDiffBump z := ⟨r,(r+R)/2,hr,by linarith only [rR]⟩
  let η : SpaceModel→ℝ := b
  have hη : SmoothLocalTest Ω η := by
    refine ⟨b.contDiff,b.hasCompactSupport,?_⟩
    change tsupport (b : SpaceModel→ℝ)⊆ball z R
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by change (r+R)/2<R; linarith only [rR])
  have pl (x : SpaceModel) (hx : x∈U) : η=ᶠ[𝓝 x] (fun _=>(1:ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds (show x∈ball z r from hx)] with y hy
    exact b.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hfin : (volume : Measure SpaceModel) U<⊤ :=
    (measure_mono (show (U : Set SpaceModel)⊆K from ball_subset_closedBall)).trans_lt
      (isCompact_closedBall z r).measure_lt_top
  have s₁ : (U : Set SpaceModel)⊆K := ball_subset_closedBall
  have s₂ : K⊆Ω := closedBall_subset_ball rR
  have s := s₁.trans s₂
  have jLarge : MapsTo J K (closedBall J₀ d) :=
    fun x hx=>closedBall_subset_closedBall (half_le_self hd.le) (jSmall x hx)
  have uHK : ActualGraphLocalScalarHolderBound K α B u :=
    actualGraph_local_Holder_mono_domain K Ω s₂ α B u uH
  have vHK (j : Ix3) : ActualGraphLocalScalarHolderBound K α B (v j) :=
    actualGraph_local_Holder_mono_domain K Ω s₂ α B _ (vH j)
  have jetPrice := actualGraph_Holder_true_full_jet_from_same_scalar_slots K u v α B B
    α₀ α₁.le B₀ B₀ (actualGraph_compact_ball_diameter_at_most_one z r hr₁)
    uHK vHK (fun _ _ _=>rfl)
  obtain ⟨D,D₀,Da,Dg⟩ := actualGraph_Holder_true_quasilinear_principal_and_source K _ O oO
    (isCompact_closedBall J₀ d) (convex_closedBall J₀ d) ko F G fC gC J v α
    (1+B+3*B) B (by positivity) B₀ jLarge jetPrice vHK
  have fK (i : Ix3) : ContinuousOn (F i∘J) K := (fC i).continuousOn.comp jC
    (fun x hx=>ko (jLarge hx))
  have gK : ContinuousOn (G∘J) K := gC.continuousOn.comp jC (fun x hx=>ko (jLarge hx))
  obtain ⟨P,_,Pg⟩ := actualGraph_Holder_smooth_outer_on_actual_jet K (closedBall J₀ d)
    (isCompact_closedBall J₀ d) (convex_closedBall J₀ d) J G
    (fun x hx=>(gC.contDiffAt (oO.mem_nhds (ko hx)))) α (1+B+3*B) (by positivity) jLarge jetPrice
  have gL : MemLp (G∘J) 2 ν :=
    actualGraph_local_measured_L2_from_true_closedBall_bound z r P _ gK Pg.1
  have q (i k : Ix3) := actualGraph_same_local_Hessian_produces_nonlinear_chain Ω U hfin η u W hη uC
    pl α B α₀ α₁.le B₀ uH vH iu iv iw du dw (F i) O oO J₀ d hd ko (fC i)
    (fun x hx=>jSmall x (s₁ hx)) k
  have eq := actualGraph_same_nonlinear_original_nondivergence_equation U F G J v W
    (fun i=>(fK i).mono s₁) (gK.mono s₁)
    (fun i=>(q i i).2.integrable (by norm_num : (1:ℝ≥0∞)≤2))
    (gL.integrable (by norm_num : (1:ℝ≥0∞)≤2)) (fun i=>(q i i).1) weak
  have L : ν≤μ := Measure.restrict_mono s le_rfl
  let C := B+D
  have HC (f : SpaceModel→ℝ) : ActualGraphLocalScalarHolderBound K α B f →
      ActualGraphLocalScalarHolderBound K α C f :=
    actualGraph_Holder_local_mono_constant K α B C (le_add_of_nonneg_right D₀) f
  have HD (f : SpaceModel→ℝ) : ActualGraphLocalScalarHolderBound K α D f →
      ActualGraphLocalScalarHolderBound K α C f :=
    actualGraph_Holder_local_mono_constant K α D C (le_add_of_nonneg_left B₀) f
  exact actualGraph_original_weak_solution_has_Holder_Hessian z r α C hr α₀ α₁ (add_nonneg B₀ D₀)
    u g v W A sym (pos z (mem_ball_self hr)) (HC _ uHK) (HD _ Dg) (fun j=>HC _ (vHK j)) (fun i j=>HD _ (Da i j))
    (iu.mono_measure L) (fun j=>(iv j).mono_measure L) (fun i j=>(iw i j).mono_measure L)
    (fun j φ hφ=>du j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans s⟩)
    (fun i j φ hφ=>dw i j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans s⟩) eq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_material_nonlinear_Holder_Hessian
