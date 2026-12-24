import C30RTod6EveryGenuineMixedParameterAndSpacetimeDerivativeOfTheSameSmoothRawReflectionDefectVanishesOnItsAxisAndHasArbitraryUniformRadialGain
import C30RSeatEndsTheGenuineAngularReflectionBlendPreservesEveryOrderOfFlatnessOfAllSpacetimeWordsUniformlyOverTheOriginalCompactParameterFamily

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "P" => (ℝ×SpaceTimeModel)
local notation "dir" => c30rTod6ParameterSpacetimeDirection

private def punct:Opens P:=
 ⟨Prod.snd ⁻¹' (actualFacePositiveNormalSet:Set E),actualFacePositiveNormalSet.isOpen.preimage continuous_snd⟩

private theorem trueAngularWordEitherSpacetimeOrZero (χ:E→ℝ)
 (cs:ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)(L:List (Option Ix4)):
 EqOn (actualFaceAxisWord dir L (χ∘Prod.snd)) (fun _ :P=>0) punct ∨
 ∃I:List Ix4,I.length=L.length ∧
   EqOn (actualFaceAxisWord dir L (χ∘Prod.snd)) ((actualFaceAxisWord actualFaceAmbientAxis I χ)∘Prod.snd) punct:=by
 induction L with
 | nil=>right;exact ⟨[],rfl,fun _ _=>rfl⟩
 | cons k L ih=>
   rcases ih with vanish|⟨I,len,leg⟩
   · left;intro q hq
     have germ:=punct.isOpen.eventually_mem hq
     have eq:actualFaceAxisWord dir L (χ∘Prod.snd)=ᶠ[𝓝 q](fun _ :P=>0):=germ.mono (fun _ h=>vanish h)
     change fderiv ℝ (actualFaceAxisWord dir L (χ∘Prod.snd)) q (dir k)=0
     rw [eq.fderiv_eq];simp
   · let K:=actualFaceAxisWord actualFaceAmbientAxis I χ
     have chain(q:P)(hq:q∈punct):fderiv ℝ (actualFaceAxisWord dir L (χ∘Prod.snd)) q=
       (fderiv ℝ K q.2).comp (ContinuousLinearMap.snd ℝ ℝ E):=by
       have eq:actualFaceAxisWord dir L (χ∘Prod.snd)=ᶠ[𝓝 q](K∘Prod.snd):=
         (punct.isOpen.eventually_mem hq).mono (fun _ h=>leg h)
       have smoothK:ContDiffAt ℝ ∞ K q.2:=
         (actualFace_actualAxisWord_is_smooth _ I _ χ cs).contDiffAt (actualFacePositiveNormalSet.isOpen.mem_nhds hq)
       rw [eq.fderiv_eq]
       exact ((smoothK.differentiableAt (by simp)).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).fderiv
     cases k with
     | none=>
       left;intro q hq
       change fderiv ℝ (actualFaceAxisWord dir L (χ∘Prod.snd)) q (dir none)=0
       rw [chain q hq];change fderiv ℝ K q.2 0=0;exact map_zero _
     | some j=>
       right;refine ⟨j::I,by simp [len],?_⟩
       intro q hq
       change fderiv ℝ (actualFaceAxisWord dir L (χ∘Prod.snd)) q (dir (some j))=_
       rw [chain q hq];rfl

private theorem angularCost (χ:E→ℝ)(proj:∀z,χ (actualFaceNormalProjection z)=χ z)
 (scale:∀r:ℝ,0<r→∀z,χ (r • z)=χ z)(cs:ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)
 (L:List (Option Ix4)):
 ∃A≥0,∀p:P,p∈punct→
 |actualFaceAxisWord dir L (χ∘Prod.snd) p|≤A/(actualGraphNormalRadius p.2)^L.length:=by
 rcases trueAngularWordEitherSpacetimeOrZero χ cs L with van|⟨I,len,leg⟩
 · refine ⟨0,le_refl _,fun p hp=>?_⟩;rw [van hp];simp
 · obtain ⟨A,ap,B⟩:=actualFaceGeneralAngularWord_uniform_radial_price χ proj scale cs I
   refine ⟨A,ap,fun p hp=>?_⟩
   rw [leg hp,←len]
   exact B p.2 hp

/-- A parameter differentiation of the angular direction selector costs nothing:
the selector has no dependence on that parameter. A spatial angular derivative
may cost its true radial power, which is paid by the same raw physical metric
defect, including its own interleaved parameter derivatives. -/
theorem c30rTod6_the_one_original_angular_switch_times_a_spatially_flat_smooth_parameter_family_has_arbitrary_zero_order_for_every_actual_mixed_parameter_and_spacetime_word_before_crossing_the_axis
 (U:Opens E)(χ:E→ℝ)(proj:∀z,χ (actualFaceNormalProjection z)=χ z)
 (scale:∀r:ℝ,0<r→∀z,χ (r • z)=χ z)(cs:ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)
 (f:P→ℝ)(sm:∀p:P,p.2∈U→ContDiffAt ℝ ∞ f p)
 (flat:∀(t:ℝ)(z:E),z∈U→actualGraphNormalRadius z=0→∀I:List Ix4,
   actualFaceAxisWord actualFaceAmbientAxis I (fun y=>f (t,y)) z=0)
 (S:Set ℝ)(sc:IsCompact S)(p:E)(axis:actualGraphNormalRadius p=0)(r:ℝ)(sub:closedBall p r⊆U)
 (n:ℕ)(L:List (Option Ix4)):
 ∃C≥0,∀s∈S,∀z∈closedBall p r,0<actualGraphNormalRadius z→
 |actualFaceAxisWord dir L (fun x:P=>χ x.2*f x) (s,z)|≤C*(actualGraphNormalRadius z)^n:=by
 classical
 choose A A₀ HA using angularCost χ proj scale cs
 choose B B₀ HB using
   c30rTod6_the_physical_raw_smooth_reflection_defect_has_an_arbitrary_normal_power_even_after_any_mixed_deformation_and_spacetime_word_on_the_same_compact_angle_ball U f sm flat S sc p axis r sub
 let M:=fun (a:List (Option Ix4)×List (Option Ix4))=>A a.1*B (a.1.length+n) a.2
 have mp(a):0≤M a:=mul_nonneg (A₀ _) (B₀ _ _)
 have pp(P₀:List (List (Option Ix4)×List (Option Ix4))):0≤(P₀.map M).sum:=by
   induction P₀ with
   | nil=>simp
   | cons a l ih=>simp only [List.map_cons,List.sum_cons];exact add_nonneg (mp a) ih
 let P₀:=actualFaceLeibnizSplits L
 refine ⟨(P₀.map M).sum,pp P₀,?_⟩
 intro s hs z hz hr
 let u:=actualGraphNormalRadius z
 let J:=fun a:List (Option Ix4)×List (Option Ix4)=>
   actualFaceAxisWord dir a.1 (χ∘Prod.snd) (s,z)*actualFaceAxisWord dir a.2 f (s,z)
 let V:Opens P:=⟨Prod.snd ⁻¹' (U:Set E),U.isOpen.preimage continuous_snd⟩
 let O:=V⊓punct
 have xy:(s,z)∈O:=⟨sub hz,hr⟩
 have hχ:ContDiffOn ℝ ∞ (χ∘(Prod.snd:P→E)) (O:Set P):=by
   apply cs.comp contDiff_snd.contDiffOn
   intro w hw
   exact hw.2
 have hf:ContDiffOn ℝ ∞ f O:=fun q h=>(sm q h.1).contDiffWithinAt
 have lz:=actualFace_axisWord_true_Leibniz dir (χ∘Prod.snd) f L O hχ hf xy
 have item(a):|J a|≤M a*u^n:=by
   unfold J;rw [abs_mul]
   have b:=mul_le_mul (HA a.1 (s,z) hr) (HB (a.1.length+n) a.2 s hs z hz) (abs_nonneg _) (div_nonneg (A₀ _) (pow_nonneg hr.le _))
   refine b.trans_eq ?_
   change (A a.1/u^a.1.length)*(B (a.1.length+n) a.2*u^(a.1.length+n))=M a*u^n
   unfold M
   rw [pow_add]
   have un : u^a.1.length ≠ 0 := pow_ne_zero _ (show u ≠ 0 from hr.ne')
   calc
    _ = ((A a.1/u^a.1.length)*u^a.1.length)*(B (a.1.length+n) a.2*u^n) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ un]; ring
 have bd(T:List (List (Option Ix4)×List (Option Ix4))):|(T.map J).sum|≤(T.map M).sum*u^n:=by
   induction T with
   | nil=>simp
   | cons a t ih=>rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul];exact (abs_add_le _ _).trans (add_le_add (item a) ih)
 change |actualFaceAxisWord dir L (fun x:P=>(χ∘Prod.snd) x*f x) (s,z)|≤(P₀.map M).sum*u^n
 rw [lz];exact bd P₀

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_one_original_angular_switch_times_a_spatially_flat_smooth_parameter_family_has_arbitrary_zero_order_for_every_actual_mixed_parameter_and_spacetime_word_before_crossing_the_axis
