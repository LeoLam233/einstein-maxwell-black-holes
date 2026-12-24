import integration_tod3.SpinActualEachFixedOriginalGrowingSeedWithItsTrueGeometricRimProducesAllLocalDiracDataWithoutAssumingAnySpinorSequence
import integration_tod3.SpinActualUnreflectedGrowingZeroTail
import integration_tod3.SpinActualMarkedGrowingNativeDiracReceipt

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] {A:ActualSpatialMetricAtlas M}

omit [Fintype I] in
theorem actual_spin_a_property_true_deep_on_one_original_marked_end_is_true_on_whole_open_neighborhoods_deep_on_that_same_end
    (D:ActualSpinEndHeightCover M I) (i:I) (P:M→Prop) (h:∀ᶠ x in D.markedEndFilter i,P x):
    ∀ᶠ x in D.markedEndFilter i,∀ᶠ z in 𝓝 x,P z:=by
  obtain ⟨s,all⟩:=(D.eventually_on_same_marked_end i P).1 h
  apply (D.eventually_on_same_marked_end i _).2
  refine ⟨s+1,fun x hx high=>?_⟩
  have d:ContinuousAt (D.depth i) x:=(D.depthSmooth i).continuousOn.continuousAt ((D.tailOpen i).mem_nhds hx)
  have late: s<D.depth i x:=by linarith
  filter_upwards [(D.tailOpen i).eventually_mem hx,d (Ioi_mem_nhds late)] with z hz hq
  exact all z hz (le_of_lt hq)

theorem actual_spin_the_true_total_height_escapes_on_each_individual_original_end
    (D:ActualSpinEndHeightCover M I) (i:I):Tendsto D.height (D.markedEndFilter i) atTop:=by
  apply tendsto_atTop.mpr
  intro s
  refine (D.eventually_on_same_marked_end i _).2 ⟨max 2 s,fun x hx high=>?_⟩
  rw [D.height_on_end i hx,actual_spin_depth_profile_far _ ((le_max_left _ _).trans high)]
  exact (le_max_right _ _).trans high

theorem actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face
    (D:ActualSpinEndHeightCover M I) (i:I) (n:ℕ):Tendsto (actualOriginalGrowingTau D n) (D.markedEndFilter i) (𝓝 0):=by
  have tot:=actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i
  have pow:Tendsto (fun x=>(1+D.height x)^2) (D.markedEndFilter i) atTop:=by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [tot.eventually_ge_atTop (max r 2)] with x hx
    have rr:=(le_max_left r 2).trans hx
    have pp:=(le_max_right r 2).trans hx
    nlinarith only [rr,pp,sq_nonneg (D.height x)]
  have h:= (tendsto_inv_atTop_zero.comp pow).const_mul (actualOriginalGrowingEpsilon n)
  change Tendsto (fun x=>actualOriginalGrowingEpsilon n*((1+D.height x)^2)⁻¹) _ _
  simpa only [Function.comp_apply,mul_zero] using h

theorem actual_spin_in_the_original_one_ended_growing_test_all_other_tails_have_zero_spin_current_and_the_distinguished_one_is_purely_the_actual_Maxwell_radial_error
    (D:ActualSpinEndHeightCover M I) (F:ActualC30RMarkedSpinLift A) (E Z:RestActualSpatialDivergenceField A)
    (inverse:∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (t:M→ℝ) (ts:restActualSpatialWrittenSmooth A t) (tR:∀x,0≤t x ∧ t x≤1)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos:∀p y,y∈(A.chart p).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (i:I) (p:M) (T:D.tail i⊆(A.chart p).source) (σ:ℝ) (sign:σ=1∨σ= -1)
    (mark:∀y∈(A.chart p).target,F.coframe p=ᶠ[𝓝 y] fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z))
    (ψ:∀x,F.PhysicalFiber x) (Ψ:F.SmoothSection ψ) (supp:F.sectionSupport ψ⊆D.tail i)
    (Λ:M→ℝ) (Ls:restActualSpatialWrittenSmooth A Λ) (grows:Tendsto Λ (D.markedEndFilter i) atTop)
    (trace:∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ x)^2)
    (k u:ℝ) (kp:0<k) (dir:∀ᶠ x in D.markedEndFilter i,Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))≤u*Real.exp (-k*D.height x))
    (side:∀ᶠ x in D.markedEndFilter i,t x≤4/5)
    (ends:∀j,∃c:ℝ,0≤c ∧ ∀ᶠ x in D.markedEndFilter j,|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c)
    (H B:ℝ) (b0:0≤B):
    let d:=fun x=>actualNativeFrameD (A.metric p) (D.height ∘ (A.chart p).symm) ((A.chart p) x)
    let a:=fun x=>dot (d x) (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) ((A.chart p) x))
    (∀ᶠ x in D.markedEndFilter i,|a x/Λ x|≤H ∧ dot (d x) (d x)≤B^2) →
    Tendsto (fun x=>Λ x*(E.pairing D.height x-Z.pairing D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) →
    ∀n j,Tendsto (actualOneOriginalGrowingEndRim F (actualOriginalGrowingTau D n) t E Z
      (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
      (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n) ts sm sym tr ψ Ψ D.height) (D.markedEndFilter j) (𝓝 0):=by
  intro d a bounds maxwell n j
  let τ:=actualOriginalGrowingTau D n
  let τs:=actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n
  let τp:=actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n
  have τL:=actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face D j n
  have tj:∀ᶠ x in D.markedEndFilter j,x∈D.tail j:=(D.eventually_on_same_marked_end j _).2 ⟨0,fun _ hx _=>hx⟩
  obtain ⟨c,_,est⟩:=ends j
  by_cases ji:j=i
  · subst j
    have yt (x:M) (hx:x∈D.tail i):A.chart p x∈(A.chart p).target:=(A.chart p).map_source (T hx)
    have sc:=actual_spin_a_property_true_deep_on_one_original_marked_end_is_true_on_whole_open_neighborhoods_deep_on_that_same_end D i _ trace
    have germ:∀ᶠ x in D.markedEndFilter i,(fun w=>F.squaredNorm (ψ ((A.chart p).symm w)))=ᶠ[𝓝 (A.chart p x)] (fun w=>(Λ ((A.chart p).symm w))^2):=by
      filter_upwards [tj,sc] with x hx hs
      have v:Tendsto (A.chart p).symm (𝓝 (A.chart p x)) (𝓝 x):=by
        have w:Tendsto (A.chart p).symm (𝓝 (A.chart p x)) (𝓝 ((A.chart p).symm (A.chart p x))):=(A.chart p).continuousAt_symm (yt x hx)
        rw [(A.chart p).left_inv (T hx)] at w
        exact w
      exact v.eventually hs
    have ep:=est.mono (fun x z=>calc |E.pairing D.height x-Z.pairing D.height x/2|≤|E.pairing D.height x|+|Z.pairing D.height x/2|:=abs_sub _ _
      _≤2*c:=by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [z.1,z.2,abs_nonneg (Z.pairing D.height x)])
    have em:=est.mono (fun x z=>calc |E.pairing D.height x+Z.pairing D.height x/2|≤|E.pairing D.height x|+|Z.pairing D.height x/2|:=abs_add_le _ _
      _≤2*c:=by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith only [z.1,z.2,abs_nonneg (Z.pairing D.height x)])
    have escapes:Tendsto (fun x=>-k*D.height x) (D.markedEndFilter i) atBot:=by
      apply tendsto_atBot.mpr
      intro r
      filter_upwards [(actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).eventually_ge_atTop (-r/k)] with x hx
      have v: -r≤D.height x*k:=(div_le_iff₀ kp).mp hx
      linarith
    have decay:Tendsto (fun x=>Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))) (D.markedEndFilter i) (𝓝 0):=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp escapes).const_mul u)
       (Eventually.of_forall (fun _=>Real.sqrt_nonneg _)) dir
    have nd:∀ᶠ x in D.markedEndFilter i, F.squaredNorm (F.physicalDirac ψ x)=sqSpin (actualNativeCovariantDirac (A.metric p) (markedSpinWrittenUnoriented F ψ p σ) (A.chart p x)):=by
      filter_upwards [tj] with x hx
      have rows (y:SpaceModel) (hy:y∈(A.chart p).target) (j k:Ix3):A.metric p y j k=A.metric p y k j:=congrFun (congrFun (sym p y hy) k) j
      have w:=actual_marked_dirac_physical_norm_reads_unoriented_native F ψ Ψ p (A.chart p x) (yt x hx) σ sign rows (pos p) (mark _ (yt x hx)) sm
      dsimp only at w
      rw [(A.chart p).left_inv (T hx)] at w
      exact w
    exact actual_unreflected_growing_true_rim_boundary_limit F τ t D.height Λ ψ Ψ τs τp ts
      (actual_smooth_physical_scalar_reads_native inverse D.height_smooth) E Z sym pos tr sm (fun _=>p) id (fun _=>σ)
      (tj.mono (fun x hx=>⟨T hx,sign,mark _ (yt x hx)⟩)) germ
      (tj.mono (fun x hx=>((Ls p).contDiffAt ((A.chart p).open_target.mem_nhds (yt x hx))).differentiableAt (by simp)))
      grows τL side B (2*c) (2*c) H b0 ep em (bounds.mono (fun _ h=>h.1)) maxwell (bounds.mono (fun _ h=>h.2))
      (decay.congr' (nd.mono (fun _ h=>congrArg Real.sqrt h)))
  · have off:∀ᶠ x in D.markedEndFilter j,x∉F.sectionSupport ψ:=tj.mono (fun x hx s=>(Set.disjoint_left.mp (D.sep j i ji)) hx (supp s))
    exact actual_unreflected_one_true_far_end_where_spinor_is_zero_is_small F τ t D.height ψ Ψ τs τp ts E Z sym tr sm id off τL (Eventually.of_forall tR) c est

#print axioms actual_spin_in_the_original_one_ended_growing_test_all_other_tails_have_zero_spin_current_and_the_distinguished_one_is_purely_the_actual_Maxwell_radial_error
end
end EMClassification.Tod3.SpinEnd