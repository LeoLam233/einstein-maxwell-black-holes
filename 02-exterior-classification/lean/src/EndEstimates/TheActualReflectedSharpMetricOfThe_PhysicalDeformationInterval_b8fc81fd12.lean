import C30RTod6TheOneOriginalAngularReflectionSwitchPreservesArbitraryRadialGainForAllTrueParameterAndSpacetimeMixedDerivativesOfTheActualCanonicalFamily
import C30RTod6TheTrueZeroExtensionOfAMixedParameterAndSpacetimeFlatAngularCorrectionIsJointlySmoothFromActualQuadraticMixedJetPricesWithNoContinuityAssumedAtTheAxis
import C30RTod6PhysicalRegularFace

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "P"=>(ℝ×SpaceTimeModel)

private def slot : Option Ix4→(P→L[ℝ]ℝ)
 | none=>ContinuousLinearMap.fst ℝ ℝ E
 | some i=>(PiLp.proj 2 (fun _:Ix4=>ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ E)

private theorem physicalFiveSlotsReconstituteTheWholeParameterAndDisplacement (x:P):
 ∑ i:Option Ix4,(slot i x) • c30rTod6ParameterSpacetimeDirection i=x:=by
 rw [Fintype.sum_option]
 let a:=fun k:Ix4=>x.2 k • actualFaceAmbientAxis k
 have eq(k:Ix4):slot (some k) x • c30rTod6ParameterSpacetimeDirection (some k)=(0,a k):=by
   change x.2 k • ((0,actualFaceAmbientAxis k):P)=(0,a k)
   apply Prod.ext
   · change x.2 k * 0 = 0
     exact mul_zero _
   · rfl
 have t:slot none x • c30rTod6ParameterSpacetimeDirection none=(x.1,0):=by
   change x.1 • ((1,0):P)=(x.1,0);simp
 rw [t];simp_rw [eq]
 have put:(∑i:Ix4,((0,a i):P))=(0,∑i:Ix4,a i):=by
   simp only [Fin.sum_univ_four]
   apply Prod.ext
   · change (((0:ℝ)+0)+0)+0=0; norm_num
   · rfl
 rw [put,show (∑i:Ix4,a i)=x.2 from actualFaceAmbientAxis_sum x.2]
 simp

private def ambientRoom (U:Opens E):Opens P:=
 ⟨Prod.snd ⁻¹' (U:Set E),U.isOpen.preimage continuous_snd⟩

private theorem trueJointCorrection (U:Opens E)(f:P→ℝ)
 (sm:∀p:P,p.2∈U→ContDiffAt ℝ ∞ f p)
 (flat:∀(t:ℝ)(z:E),z∈U→actualGraphNormalRadius z=0→∀I:List Ix4,
   actualFaceAxisWord actualFaceAmbientAxis I (fun y=>f (t,y)) z=0):
 ContDiffOn ℝ ∞ (fun q:P=>actualFaceNullAngularSwitch q.2*f q) (ambientRoom U):=by
 let O:=ambientRoom U
 let V:=ambientRoom actualFacePositiveNormalSet
 apply c30rTod6_the_single_physical_correction_on_a_real_parameter_and_spacetime_domain_is_jointly_smooth_when_its_true_mixed_words_have_a_quadratic_zero_at_the_axis
   c30rTod6ParameterSpacetimeDirection slot physicalFiveSlotsReconstituteTheWholeParameterAndDisplacement O V
 · have χ:ContDiffOn ℝ ∞ (actualFaceNullAngularSwitch∘(Prod.snd:P→E)) ((O⊓V:Opens P):Set P):=by
     apply actualFaceNullAngularSwitch_smoothOn_positive.comp contDiff_snd.contDiffOn
     intro q h
     exact h.2
   exact χ.mul (fun q h=>(sm q h.1).contDiffWithinAt)
 · intro x ux vx
   have zr:actualGraphNormalRadius x.2=0:=le_antisymm (not_lt.mp vx) (Real.sqrt_nonneg _)
   have a:f x=0:=flat x.1 x.2 ux zr []
   simp only [a,mul_zero]
 · intro p up vp I
   have zp:actualGraphNormalRadius p.2=0:=le_antisymm (not_lt.mp vp) (Real.sqrt_nonneg _)
   obtain ⟨d,dp,sub⟩:=Metric.isOpen_iff.mp U.isOpen p.2 up
   let S:=closedBall p.1 1
   obtain ⟨C,cp,price⟩:=
     c30rTod6_the_one_original_angular_switch_times_a_spatially_flat_smooth_parameter_family_has_arbitrary_zero_order_for_every_actual_mixed_parameter_and_spacetime_word_before_crossing_the_axis
       U actualFaceNullAngularSwitch actualFaceNullAngularSwitch_projection actualFaceNullAngularSwitch_scale
       actualFaceNullAngularSwitch_smoothOn_positive f sm flat S (isCompact_closedBall _ _) p.2 zp (d/2)
       ((closedBall_subset_ball (show d/2<d by linarith only [dp])).trans sub) 2 I
   refine ⟨C,cp,?_⟩
   have fstEv:∀ᶠ q:P in 𝓝 p,q.1∈ball p.1 1:=continuous_fst.continuousAt.eventually (ball_mem_nhds p.1 zero_lt_one)
   have sndEv:∀ᶠ q:P in 𝓝 p,q.2∈ball p.2 (d/2):=continuous_snd.continuousAt.eventually (ball_mem_nhds p.2 (half_pos dp))
   filter_upwards [fstEv,sndEv] with q h₁ h₂
   intro pos
   have h:=price q.1 (ball_subset_closedBall h₁) q.2 (ball_subset_closedBall h₂) pos
   have c₁:‖q.2-p.2‖≤‖q-p‖:=le_max_right _ _
   have c₂:actualGraphNormalRadius q.2≤‖q-p‖:=(actualFaceNormalRadius_le_distance_from_axis p.2 q.2 zp).trans c₁
   exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) c₂ 2) cp)

/-- Applies to the literal symmetric record in #2316; its values off the
physical positive wedge are not replaced by a different signed extension.
The derivative in the closed physical parameter is tested on any actual
smooth open real parameterization of that interval. -/
theorem c30rTod6_the_same_actual_canonical_chamber_metric_after_the_original_two_null_reflections_is_jointly_smooth_in_all_spacetime_and_open_covering_parameter_variables_including_the_axis
 (S:Set ℝ)(τ:ℝ→ℝ)(tc:ContDiff ℝ ∞ τ)(range:∀t,τ t∈S)
 (U:Opens E)(g:ℝ→Cov2)
 (sG:∀s∈S,∀q∈U,∀i j,ContDiffAt ℝ ∞ (fun w:P=>g w.1 w.2 i j) (s,q))
 (rev:MapsTo actualFaceReflectLinear U U)
 (model:∀s∈S,∃B:Cov2,(∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) ∧ actualGraphFaceMetricPull B=B ∧
    ∀z∈U,0≤z 0→0≤z 1→B z=g s z):
 ∀i j:Ix4,ContDiffOn ℝ ∞ (fun w:P=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g (τ w.1))) w.2 i j)
  (Prod.snd ⁻¹' (U:Set E)):=by
 let turn:P→P:=fun p=>(τ p.1,p.2)
 let reverse:P→P:=fun p=>(τ p.1,actualFaceReflectLinear p.2)
 have dc:ContDiff ℝ ∞ turn:=(tc.comp contDiff_fst).prodMk contDiff_snd
 have revc:ContDiff ℝ ∞ reverse:=(tc.comp contDiff_fst).prodMk (actualFaceReflectLinear.contDiff.comp contDiff_snd)
 have raw(k l:Ix4)(p:P)(hp:p.2∈U):ContDiffAt ℝ ∞ (fun w:P=>g (τ w.1) w.2 k l) p:=by
   let A:P→ℝ:=fun q=>g q.1 q.2 k l
   have a:ContDiffAt ℝ ∞ A (turn p):=sG _ (range _) _ hp k l
   exact a.comp p dc.contDiffAt
 have opposite(k l:Ix4)(p:P)(hp:p.2∈U):ContDiffAt ℝ ∞ (fun w:P=>actualGraphFaceMetricPull (g (τ w.1)) w.2 k l) p:=by
   let A:P→ℝ:=fun q=>g q.1 q.2 k l
   let c:=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l
   have a:ContDiffAt ℝ ∞ A (reverse p):=sG _ (range _) _ (rev hp) k l
   have q:ContDiffAt ℝ ∞ (fun w:P=>c*A (reverse w)) p:=contDiffAt_const.mul (a.comp p revc.contDiffAt)
   have read:(fun w:P=>actualGraphFaceMetricPull (g (τ w.1)) w.2 k l)=(fun w:P=>c*A (reverse w)):=by
     funext w
     change _=c*g (τ w.1) (actualFaceReflectLinear w.2) k l
     rw [actualFaceReflectLinear_reads_same];rfl
   exact read.symm ▸ q
 have b(k l:Ix4):ContDiffOn ℝ ∞ (fun w:P=>actualFaceNullBlendedMetric (g (τ w.1)) w.2 k l) (ambientRoom U):=by
   let f:P→ℝ:=fun w=>g (τ w.1) w.2 k l-actualGraphFaceMetricPull (g (τ w.1)) w.2 k l
   have fs(p:P)(hp:p.2∈U):ContDiffAt ℝ ∞ f p:=(raw k l p hp).sub (opposite k l p hp)
   have flat(t:ℝ)(z:E)(hz:z∈U)(zr:actualGraphNormalRadius z=0)(I:List Ix4):
     actualFaceAxisWord actualFaceAmbientAxis I (fun w=>f (t,w)) z=0:=by
     obtain ⟨B,bs,sym,phys⟩:=model (τ t) (range t)
     have gs(a b:Ix4):ContDiffOn ℝ ∞ (fun w=>g (τ t) w a b) U:=by
       intro v hv
       let F:P→ℝ:=fun q=>g q.1 q.2 a b
       let ins:E→P:=fun v=>(τ t,v)
       have q:ContDiffAt ℝ ∞ F (ins v):=sG _ (range t) v hv a b
       exact (q.comp v (show ContDiffAt ℝ ∞ ins v from contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
     exact the_original_signed_field_minus_its_true_two_normal_pullback_has_every_genuine_spacetime_derivative_zero_on_the_same_corner_of_that_reflected_room (g (τ t)) B U rev gs bs sym phys z hz zr k l I
   have correction:=trueJointCorrection U f fs flat
   have r:ContDiffOn ℝ ∞ (fun p:P=>actualGraphFaceMetricPull (g (τ p.1)) p.2 k l) (ambientRoom U):=
     fun p hp=>(opposite k l p hp).contDiffWithinAt
   exact r.add correction
 intro i j
 exact ((b i j).add (b j i)).div_const 2

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_actual_canonical_chamber_metric_after_the_original_two_null_reflections_is_jointly_smooth_in_all_spacetime_and_open_covering_parameter_variables_including_the_axis
