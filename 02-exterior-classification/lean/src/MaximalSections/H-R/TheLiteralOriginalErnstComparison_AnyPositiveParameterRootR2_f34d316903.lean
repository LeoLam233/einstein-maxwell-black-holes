import C30RTod6TheActualNormalizedErnstCubeRootIsUniformlyPositiveAndBoundedOnAllParametersNearATrueFinitePhysicalAngularFace
import C30RTod5TheSameUnchangedRawMetricProducesItsOpenTrueParameterRoomR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix C30RSeatEnds
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "Data₄" => (ℝ×ℝ×ℝ×ℝ)
local notation "Data₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S] {H:ClassificationInput (M:=M) (S:=S)}

private def actualComparisonScaleData(z:ℝ×Data₄):Data₈:=
 ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,0,0,0]

private def actualComparisonScaleRead(z:ℝ×Data₄):ℝ:=
 actualSharpEightD (actualComparisonScaleData z)/actualSharpEightQ (actualComparisonScaleData z)

private theorem c30rTod5_actual_comparison_scale_reads_the_literal_four_ernst_scalars
 (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(x:M):
 c30rGlobalL Q s x=actualComparisonScaleRead (s,(c30rOriginalF H x,Q.a x,Q.b x,Q.ψ x)):=by
 let p:=actualComparisonScaleData (s,(c30rOriginalF H x,Q.a x,Q.b x,Q.ψ x))
 have d:actualPhysicalD H Q.a Q.b Q.ψ s x=actualSharpEightD p:=by
   unfold actualPhysicalD actualPhysicalChi actualPhysicalErnst denominator Complex.normSq
   simp [p,actualComparisonScaleData,actualSharpEightD,c30rOriginalF,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
 change actualPhysicalD H Q.a Q.b Q.ψ s x / _=actualSharpEightD p / actualSharpEightQ p
 rw [d];rfl

private theorem c30rTod5_the_true_scalar_ernst_rectangle_with_a_positive_denominator_has_a_uniform_cube_root
 (Q:ActualNormalizedErnstPotentials H)(δ B C upper:ℝ)(δ0:0≤δ)
 (safe:∀s∈Icc δ (1:ℝ),((1-s)/(1+s))*upper<1):
 ∃L≥1,∀s∈Icc δ (1:ℝ),∀x:M,
  -B≤c30rOriginalF H x→c30rOriginalF H x≤upper→
  |Q.a x|≤C→|Q.b x|≤C→|Q.ψ x|≤C→
  (c30rGlobalL Q s x)^(1/3:ℝ)≤L:=by
 let K:Set (ℝ×Data₄):=Icc δ 1×ˢ(Icc (-B) upper×ˢ(Icc (-C) C×ˢ(Icc (-C) C×ˢIcc (-C) C)))
 have kc:IsCompact K:=isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
 have bc:Continuous actualComparisonScaleData:=by
   apply continuous_pi;intro i;fin_cases i <;> simp only [actualComparisonScaleData,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> fun_prop
 let g:=fun w:ℝ×Data₄=>(actualComparisonScaleRead w)^(1/3:ℝ)
 have co:ContinuousOn g K:=by
   intro v hv
   let p:=actualComparisonScaleData v
   have sp:0≤v.1:=δ0.trans hv.1.1
   have s1:v.1≤1:=hv.1.2
   have fp:v.2.1≤upper:=hv.2.1.2
   have splus:0<1+v.1:=by linarith only [sp]
   have lamb0:0≤(1-v.1)/(1+v.1):=div_nonneg (sub_nonneg.mpr s1) splus.le
   have nq:0<actualSharpEightQ p:=by
     have e:actualSharpEightQ p=1-((1-v.1)/(1+v.1))*v.2.1:=by
       simp [p,actualComparisonScaleData,actualSharpEightQ,actualSharpEightLambda]
     rw [e]
     exact sub_pos.mpr ((mul_le_mul_of_nonneg_left fp lamb0).trans_lt (safe v.1 hv.1))
   have hd:Continuous actualSharpEightD:=by unfold actualSharpEightD;fun_prop
   have pn:1+p 0≠0:=splus.ne'
   have hl:ContinuousAt (fun w:Data₈=>(1-w 0)/(1+w 0)) p:=
     (continuousAt_const.sub ((continuous_apply (0:Fin 8)).continuousAt)).div (continuousAt_const.add ((continuous_apply (0:Fin 8)).continuousAt)) pn
   have hq:ContinuousAt actualSharpEightQ p:=continuousAt_const.sub (hl.mul (continuous_apply (1:Fin 8)).continuousAt)
   have r:ContinuousAt actualComparisonScaleRead v:=by
     change ContinuousAt ((fun z:Data₈=>actualSharpEightD z/actualSharpEightQ z) ∘ actualComparisonScaleData) v
     exact (hd.continuousAt.div hq nq.ne').comp bc.continuousAt
   exact (r.rpow_const (Or.inr (by norm_num))).continuousWithinAt
 obtain ⟨m,hm⟩:=kc.bddAbove_image co
 refine ⟨max 1 m,le_max_left _ _,?_⟩
 intro s hs x fx fy a b t
 have belongs:(s,(c30rOriginalF H x,Q.a x,Q.b x,Q.ψ x))∈K:=
    ⟨hs,⟨⟨fx,fy⟩,⟨abs_le.mp a,⟨abs_le.mp b,abs_le.mp t⟩⟩⟩⟩
 rw [c30rTod5_actual_comparison_scale_reads_the_literal_four_ernst_scalars]
 exact (hm (mem_image_of_mem _ belongs)).trans (le_max_right _ _)


/-- The original fixed positive parameter band needs only the strict old
physical f bound; the endpoint value one of the closed scalar box is safe. -/
theorem c30rTod5_the_literal_positive_band_ernst_scalar_ranges_give_one_uniform_actual_cube_root_lapse_price
 (Q:ActualNormalizedErnstPotentials H)(δ B C:ℝ)(dp:0<δ):
 ∃L≥1,∀s∈Icc δ (1:ℝ),∀x:M,
  -B≤c30rOriginalF H x→c30rOriginalF H x≤1→
  |Q.a x|≤C→|Q.b x|≤C→|Q.ψ x|≤C→
  (c30rGlobalL Q s x)^(1/3:ℝ)≤L:=by
 apply c30rTod5_the_true_scalar_ernst_rectangle_with_a_positive_denominator_has_a_uniform_cube_root Q δ B C 1 dp.le
 intro s hs
 have pos:0<s:=dp.trans_le hs.1
 rw [mul_one]
 exact (div_lt_iff₀ (by linarith only [pos])).mpr (by linarith only [pos])

/-- On the actual extreme screen f is at most one half for all sufficiently
small physical scales. The true cube-root lapse normalization thus has
one finite upper bound through s=0, with no positive-band head. -/
theorem c30rTod5_the_actual_extreme_f_separation_gives_one_true_cube_root_lapse_price_through_the_closed_parameter_endpoint_zero
 (Q:ActualNormalizedErnstPotentials H)(B C:ℝ):
 ∃L≥1,∀s∈Icc (0:ℝ) 1,∀x:M,
  -B≤c30rOriginalF H x→c30rOriginalF H x≤1/2→
  |Q.a x|≤C→|Q.b x|≤C→|Q.ψ x|≤C→
  (c30rGlobalL Q s x)^(1/3:ℝ)≤L:=by
 apply c30rTod5_the_true_scalar_ernst_rectangle_with_a_positive_denominator_has_a_uniform_cube_root Q 0 B C (1/2) le_rfl
 intro s hs
 have sl:0≤s:=hs.1
 have lam: (1-s)/(1+s)≤1:=(div_le_iff₀ (by linarith only [sl])).mpr (by linarith only [sl])
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right lam (by norm_num)) (by norm_num)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_positive_band_ernst_scalar_ranges_give_one_uniform_actual_cube_root_lapse_price
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_f_separation_gives_one_true_cube_root_lapse_price_through_the_closed_parameter_endpoint_zero
