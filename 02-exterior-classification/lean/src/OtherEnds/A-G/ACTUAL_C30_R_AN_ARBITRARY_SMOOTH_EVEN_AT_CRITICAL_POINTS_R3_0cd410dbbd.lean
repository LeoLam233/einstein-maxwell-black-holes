import TOD4_CORNER_ACTUAL_S1_ACTUAL_TARGET_BUMP_MOVE_R4
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_ALL_FDERIV_R5
import NULL_AREA_BOX_FRAME_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic MeasureTheory
open scoped Interval BigOperators

/-- Smooth parameter integral in the *three-dimensional* quotient chart.
The existing native compact-segment formula is four dimensional; restrict its
parameter to the canonical linear spatial summand. -/
private theorem originalSpatialTranslationAverageSmooth
    (f:SpaceModel→ℝ)(fs:ContDiff ℝ ∞ f)(a:SpaceModel):
    ContDiff ℝ ∞ (fun z:SpaceModel=>∫ s in (0:ℝ)..1,f (z-s • a)):=by
  let C:=fluxBoxFrame 1 (by norm_num)
  let I:SpaceModel→L[ℝ]SpaceTimeModel:=C.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ SpaceModel)
  let P:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp C.symm.toContinuousLinearMap
  have pi(x:SpaceModel):P (I x)=x:=by
    change (C.symm (C (0,x))).2=x
    rw [C.symm_apply_apply]
  let W:=fun w:SpaceTimeModel×ℝ=>f (P w.1-w.2 • a)
  have ws:ContDiff ℝ ∞ W:=fs.comp ((P.contDiff.comp contDiff_fst).sub (contDiff_snd.smul contDiff_const))
  let Z:=fun z:SpaceTimeModel=>∫ s in (0:ℝ)..1,W (z,s)
  have zs:ContDiff ℝ ∞ Z:=contDiffOn_univ.mp (gnc_actual_smooth_parameter_integral_on_open W univ isOpen_univ (fun _ _ _ _=>ws.contDiffAt))
  have eq:Z∘I=(fun z:SpaceModel=>∫ s in (0:ℝ)..1,f (z-s • a)):= by
    funext z
    change (∫ s in (0:ℝ)..1,f (P (I z)-s • a))=_
    rw [pi]
  exact eq ▸ zs.comp I.contDiff

/-- The swept compact set and primitive are constructed for the actual test,
with no factorization in the second chart and no nonvanishing Jacobian. -/
theorem originalSection_arbitrary_spatial_translation_has_its_own_compact_swept_divergence
    (f:SpaceModel→ℝ)(fs:ContDiff ℝ ∞ f)(a:SpaceModel)(K:Set SpaceModel)
    (kc:IsCompact K)(off:∀x∉K,f x=0):
    let B:=(fun q:SpaceModel×ℝ=>q.1+q.2 • a) '' (K×ˢIcc (0:ℝ) 1)
    IsCompact B ∧ ∃J:SpaceModel→Tangent,
      (∀i,ContDiff ℝ ∞ (fun x=>J x i)) ∧ Continuous (actualSpatialCoordinateDivergence J) ∧
      (∀x∉B,J x=0 ∧ actualSpatialCoordinateDivergence J x=0) ∧
      ∀x,actualSpatialCoordinateDivergence J x=f x-f (x-a):=by
  classical
  intro B
  let h:=fun z:SpaceModel=>∫ s in (0:ℝ)..1,f (z-s • a)
  have hs:ContDiff ℝ ∞ h:=originalSpatialTranslationAverageSmooth f fs a
  let J:=fun z:SpaceModel=>fun i:Ix3=>a i*h z
  have js(i:Ix3):ContDiff ℝ ∞ (fun z=>J z i):=contDiff_const.mul hs
  have direction(x:SpaceModel):fderiv ℝ h x a=f x-f (x-a):=by
    let g:=fun t:ℝ=>f (x+t • a)
    let D:=fun t:ℝ=>∫ s in (0:ℝ)..t,g s
    have gc:Continuous g:=fs.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have d(t:ℝ):HasDerivAt D (g t) t:=intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.continuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_univ t (by simp)) gc.continuousAt
    have read(t:ℝ):h (x+t • a)=D t-D (t-1):=by
      change (∫ s in (0:ℝ)..1,f (x+t • a-s • a))=_
      have eq:(fun s:ℝ=>f (x+t • a-s • a))=fun s=>g (t-s):=by
        funext s
        change f _=f (x+(t-s) • a)
        rw [sub_smul]
        congr 1
        abel
      rw [eq,intervalIntegral.integral_comp_sub_left,sub_zero]
      have add:=intervalIntegral.integral_add_adjacent_intervals
        (gc.intervalIntegrable (μ:=volume) 0 (t-1)) (gc.intervalIntegrable (μ:=volume) (t-1) t)
      dsimp [D]
      linarith only [add]
    have dt:HasDerivAt (fun t:ℝ=>t-1) 1 0:=(hasDerivAt_id (0:ℝ)).sub_const 1
    have shifted:HasDerivAt (fun t:ℝ=>D (t-1)) (g (0-1)) 0:=by
      simpa only [Function.comp_def,mul_one] using (d (0-1)).comp 0 dt
    have hh:HasDerivAt (fun t:ℝ=>h (x+t • a)) (g 0-g (0-1)) 0:=by
      rw [funext read]
      exact (d 0).sub shifted
    have ref:HasDerivAt (fun t:ℝ=>h (x+t • a)) (fderiv ℝ h x a) 0 :=
      (hs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt a
    simpa only [g,zero_smul,add_zero,zero_sub,neg_smul,one_smul,←sub_eq_add_neg] using ref.unique hh
  have div(x:SpaceModel):actualSpatialCoordinateDivergence J x=f x-f (x-a):=by
    have dh:= (hs.differentiable (by simp) x).hasFDerivAt
    have readAxis(i:Ix3):normCutSpatialPartial (fun z=>J z i) x i=a i*fderiv ℝ h x (endUnitAxis i):=by
      unfold normCutSpatialPartial
      change fderiv ℝ ((a i) • h) x (endUnitAxis i)=_
      rw [(dh.const_smul (a i)).fderiv]
      rfl
    unfold actualSpatialCoordinateDivergence
    simp_rw [readAxis]
    have eq:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L a) (norm_actual_axis_covector_reads_same_CLM (fderiv ℝ h x))
    change normActualAxisCovector _ a=fderiv ℝ h x a at eq
    rw [norm_actual_axis_covector_evaluation] at eq
    calc
      _=∑i:Ix3,(fderiv ℝ h x (endUnitAxis i))*a i:=Finset.sum_congr rfl (fun i _=>mul_comm _ _)
      _ =_:=eq.trans (direction x)
  have cc:Continuous (actualSpatialCoordinateDivergence J):=by
    rw [funext div]
    exact fs.continuous.sub (fs.continuous.comp (continuous_id.sub continuous_const))
  refine ⟨(kc.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const)),J,js,cc,?_,div⟩
  intro x xb
  have outside(t:ℝ)(ht:t∈Icc (0:ℝ) 1):f (x-t • a)=0:=by
    apply off
    intro mem
    exact xb ⟨(x-t • a,t),⟨mem,ht⟩,by simp⟩
  have zero:h x=0:=by
    change (∫ t in (0:ℝ)..1,f (x-t • a))=0
    calc
      _=∫ _ in (0:ℝ)..1,(0:ℝ):=intervalIntegral.integral_congr (by
        intro t ht
        exact outside t (by simpa [uIcc_of_le zero_le_one] using ht))
      _ =0:=by simp
  constructor
  · funext i
    change a i*h x=0
    rw [zero,mul_zero]
  · have atZero:=outside 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
    have atOne:=outside 1 (show (1:ℝ)∈Icc 0 1 by norm_num)
    have h0:f x=0:=by simpa only [zero_smul,sub_zero] using atZero
    have h1:f (x-a)=0:=by simpa only [one_smul] using atOne
    rw [div,h0,h1,sub_self]

/-- C30R eq:degree-one, one straight segment of a chain of genuine quotient
coordinate balls, valid for arbitrary received top densities. -/
theorem originalSection_the_same_arbitrary_actual_local_top_test_and_its_translate_have_equal_signed_pullbacks_of_the_proper_physical_projection
    {X Q:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X][Nonempty X][T2Space X]
    [SecondCountableTopology X][NormalSpace X][SigmaCompactSpace X][LocallyCompactSpace X]
    [ChartedSpace SpaceModel X][IsManifold CutModel ∞ X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (cd:∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e ∘ π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (compat:∀φ:X→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (f:SpaceModel→ℝ)(fs:ContDiff ℝ ∞ f)(a:SpaceModel)(K:Set SpaceModel)(kc:IsCompact K)
    (off:∀x∉K,f x=0)
    (inside:((fun q:SpaceModel×ℝ=>q.1+q.2 • a) '' (K×ˢIcc (0:ℝ) 1))⊆e.target)
    (If:Integrable (actualOriginalProjectionLocalSignedScalar A π e f) A.volume)
    (Ig:Integrable (actualOriginalProjectionLocalSignedScalar A π e (fun x=>f (x-a))) A.volume):
    (∫x,actualOriginalProjectionLocalSignedScalar A π e f x ∂A.volume)=
       ∫x,actualOriginalProjectionLocalSignedScalar A π e (fun z=>f (z-a)) x ∂A.volume:=by
  obtain ⟨c,J,js,jc,fo,eq⟩:=originalSection_arbitrary_spatial_translation_has_its_own_compact_swept_divergence f fs a K kc off
  exact actualOriginalProjection_move_actual_quotient_test_by_compact_exact_difference A π pp pc e cd sg compat f
    (fun z=>f (z-a)) If Ig J js jc _ c inside fo eq
end
end EMClassification
#print axioms EMClassification.originalSection_the_same_arbitrary_actual_local_top_test_and_its_translate_have_equal_signed_pullbacks_of_the_proper_physical_projection
