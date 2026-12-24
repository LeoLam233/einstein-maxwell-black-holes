import C30RSeatEndsOneCompactFamilyOfGenuineSpacetimeTensorsWhoseWholeNormalDefectVanishesOnTheZeroSectionHasOneArbitraryOrderRadialGainForEveryActualSpacetimeWord

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace Tod4 WedgeEdge Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "P" => (ℝ×SpaceTimeModel)

/-- Parameter and spacetime directions are distinguished without choosing another
physical spatial frame. -/
def c30rTod6ParameterSpacetimeDirection : Option Ix4→P
 | none=>(1,0)
 | some i=>(0,actualFaceAmbientAxis i)

private def parameterRoom (U:Opens E):Opens P:=
 ⟨Prod.snd ⁻¹' (U:Set E),U.isOpen.preimage continuous_snd⟩

private def spaceLeg(i:Ix4):P:=(0,actualFaceAmbientAxis i)
private def D (a:P)(f:P→ℝ):P→ℝ:=fun p=>fderiv ℝ f p a

private theorem c30rTod6_swap_two_actual_constant_derivatives
 (f:P→ℝ)(p:P)(hf:ContDiffAt ℝ ∞ f p)(u v:P):D u (D v f) p=D v (D u f) p:=by
 have h2:ContDiffAt ℝ (1+1:WithTop ENat) f p:=hf.of_le (by simp)
 have dd:DifferentiableAt ℝ (fderiv ℝ f) p:=h2.fderiv_right_succ.differentiableAt (by decide)
 have test(a b:P):D a (D b f) p=fderiv ℝ (fderiv ℝ f) p a b:=by
   let read:(P→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ b
   have h:HasFDerivAt (D b f) (read.comp (fderiv ℝ (fderiv ℝ f) p)) p:=
     read.hasFDerivAt.comp p dd.hasFDerivAt
   change fderiv ℝ (D b f) p a=_
   rw [h.fderiv];rfl
 rw [test,test,h2.isSymmSndFDerivAt (by norm_num) u v]

private theorem commuteWithTrueSpatialWord (U:Opens P)(f:P→ℝ)(sm:ContDiffOn ℝ ∞ f U)(u:P)(I:List Ix4):
 EqOn (actualFaceAxisWord spaceLeg I (D u f)) (D u (actualFaceAxisWord spaceLeg I f)) U:=by
 induction I with
 | nil => intro p hp; rfl
 | cons i I ih=>
   intro p hp
   have germ:actualFaceAxisWord spaceLeg I (D u f)=ᶠ[𝓝 p] D u (actualFaceAxisWord spaceLeg I f):=
     (U.isOpen.eventually_mem hp).mono (fun _ h=>ih h)
   change fderiv ℝ (actualFaceAxisWord spaceLeg I (D u f)) p (spaceLeg i)=_
   rw [germ.fderiv_eq]
   exact c30rTod6_swap_two_actual_constant_derivatives _ p ((actualFace_actualAxisWord_is_smooth spaceLeg I U f sm).contDiffAt (U.isOpen.mem_nhds hp)) (spaceLeg i) u

private theorem readTrueSpatialWordAtFixedParameter (U:Opens E)(f:P→ℝ)
 (sm:ContDiffOn ℝ ∞ f (parameterRoom U))(s:ℝ)(I:List Ix4):
 EqOn (fun z:E=>actualFaceAxisWord spaceLeg I f (s,z))
  (actualFaceAxisWord actualFaceAmbientAxis I (fun z=>f (s,z))) U:=by
 induction I with
 | nil=>intro z hz;rfl
 | cons i I ih=>
   intro z hz
   let k:E→P:=fun y=>(s,y)
   let L:E→L[ℝ]P:=(0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)
   have dk:HasFDerivAt k L z:=(hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
   let F:=actualFaceAxisWord spaceLeg I f
   have inc:k z∈parameterRoom U:=hz
   have df:DifferentiableAt ℝ F (k z):=
     ((actualFace_actualAxisWord_is_smooth spaceLeg I _ f sm).contDiffAt ((parameterRoom U).isOpen.mem_nhds inc)).differentiableAt (by simp)
   have dcomp:HasFDerivAt (F∘k) ((fderiv ℝ F (k z)).comp L) z:=df.hasFDerivAt.comp z dk
   have same:(F∘k)=ᶠ[𝓝 z] actualFaceAxisWord actualFaceAmbientAxis I (fun w=>f (s,w)):=
     (U.isOpen.eventually_mem hz).mono (fun _ hw=>ih hw)
   change fderiv ℝ F (s,z) (spaceLeg i)=fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I (fun w=>f (s,w))) z (actualFaceAmbientAxis i)
   rw [←same.fderiv_eq,dcomp.fderiv];rfl

private def AllSpatialFlatAtTheTrueAxis (U:Opens E)(F:P→ℝ):Prop:=
 ∀ (s:ℝ)(z:E),z∈U→actualGraphNormalRadius z=0→∀I:List Ix4,actualFaceAxisWord spaceLeg I F (s,z)=0

private theorem flatClosedUnderAnActualJointDirection (U:Opens E)(f:P→ℝ)
 (sm:ContDiffOn ℝ ∞ f (parameterRoom U))(zero:AllSpatialFlatAtTheTrueAxis U f)(i:Option Ix4):
 AllSpatialFlatAtTheTrueAxis U (D (c30rTod6ParameterSpacetimeDirection i) f):=by
 intro s z hz zr I
 have inc:(s,z)∈parameterRoom U:=hz
 rw [commuteWithTrueSpatialWord _ f sm _ I inc]
 cases i with
 | some k=>exact zero s z hz zr (k::I)
 | none=>
   let F:=actualFaceAxisWord spaceLeg I f
   have df:DifferentiableAt ℝ F (s,z):=
     ((actualFace_actualAxisWord_is_smooth spaceLeg I _ f sm).contDiffAt ((parameterRoom U).isOpen.mem_nhds inc)).differentiableAt (by simp)
   let k:ℝ→P:=fun v=>(v,z)
   have dk:HasDerivAt k (1,0) s:=(hasDerivAt_id s).prodMk (hasDerivAt_const s z)
   have hh:HasFDerivAt F (fderiv ℝ F (s,z)) (k s):=df.hasFDerivAt
   have der:HasDerivAt (F∘k) (fderiv ℝ F (s,z) (1,0)) s:=hh.comp_hasDerivAt s dk
   have eq:F∘k=fun _ :ℝ=>(0:ℝ):=funext fun v=>zero v z hz zr I
   change fderiv ℝ F (s,z) (1,0)=0
   rw [←der.deriv,eq,deriv_const]

/-- All parameter derivatives are produced by differentiation, not by asking
for parameter derivatives of the existing spatial flatness receipts. The real
parameter may be a smooth surjective clock for the closed physical interval. -/
theorem c30rTod6_every_actual_mixed_parameter_and_spacetime_word_of_one_smooth_physical_reflection_defect_flat_in_space_for_each_parameter_is_itself_spatially_flat
 (U:Opens E)(f:P→ℝ)
 (sm:∀p:P,p.2∈U→ContDiffAt ℝ ∞ f p)
 (flat:∀(t:ℝ)(z:E),z∈U→actualGraphNormalRadius z=0→∀I:List Ix4,
   actualFaceAxisWord actualFaceAmbientAxis I (fun y=>f (t,y)) z=0)
 (L:List (Option Ix4)):
 ∀(t:ℝ)(z:E),z∈U→actualGraphNormalRadius z=0→∀I:List Ix4,
  actualFaceAxisWord actualFaceAmbientAxis I (fun y=>actualFaceAxisWord c30rTod6ParameterSpacetimeDirection L f (t,y)) z=0:=by
 let W:=parameterRoom U
 have fs:ContDiffOn ℝ ∞ f W:=fun p hp=>(sm p hp).contDiffWithinAt
 have base:AllSpatialFlatAtTheTrueAxis U f:=by
   intro t z hz zr I
   exact (readTrueSpatialWordAtFixedParameter U f fs t I hz).trans (flat t z hz zr I)
 have result (l:List (Option Ix4)):AllSpatialFlatAtTheTrueAxis U (actualFaceAxisWord c30rTod6ParameterSpacetimeDirection l f):=by
   induction l with
   | nil =>exact base
   | cons i l ih =>exact flatClosedUnderAnActualJointDirection U _ (actualFace_actualAxisWord_is_smooth _ l W f fs) ih i
 intro t z hz zr I
 exact (readTrueSpatialWordAtFixedParameter U _ (actualFace_actualAxisWord_is_smooth _ L W f fs) t I hz).symm.trans (result L t z hz zr I)

/-- The uniform price is for arbitrary interleaved real-parameter and spacetime
directions on the same physical signed room. -/
theorem c30rTod6_the_physical_raw_smooth_reflection_defect_has_an_arbitrary_normal_power_even_after_any_mixed_deformation_and_spacetime_word_on_the_same_compact_angle_ball
 (U:Opens E)(f:P→ℝ)(sm:∀p:P,p.2∈U→ContDiffAt ℝ ∞ f p)
 (flat:∀(t:ℝ)(z:E),z∈U→actualGraphNormalRadius z=0→∀I:List Ix4,
   actualFaceAxisWord actualFaceAmbientAxis I (fun y=>f (t,y)) z=0)
 (S:Set ℝ)(sc:IsCompact S)(p:E)(axis:actualGraphNormalRadius p=0)(r:ℝ)(sub:closedBall p r⊆U):
 ∀n:ℕ,∀L:List (Option Ix4),∃B≥0,∀s∈S,∀z∈closedBall p r,
 |actualFaceAxisWord c30rTod6ParameterSpacetimeDirection L f (s,z)|≤B*(actualGraphNormalRadius z)^n:=by
 intro n L
 let F:=actualFaceAxisWord c30rTod6ParameterSpacetimeDirection L f
 have smooth:ContDiffOn ℝ ∞ F (parameterRoom U):=
   actualFace_actualAxisWord_is_smooth _ L _ f (fun q hq=>(sm q hq).contDiffWithinAt)
 have read:=c30rTod6_every_actual_mixed_parameter_and_spacetime_word_of_one_smooth_physical_reflection_defect_flat_in_space_for_each_parameter_is_itself_spatially_flat U f sm flat L
 exact all_normal_radial_powers_of_every_spatial_and_two_normal_derivative_word_of_a_smooth_flat_family_on_a_true_compact_ball_are_uniform_over_the_whole_compact_parameter_family
   S sc (fun s z=>F (s,z)) U (closedBall p r) (isCompact_closedBall _ _) (convex_closedBall _ _) sub
   (actualFaceTangentialProjection_retains_axis_centered_ball p r axis)
   (fun s _ z hz=>smooth.contDiffAt ((parameterRoom U).isOpen.mem_nhds (show (s,z)∈parameterRoom U from hz)))
   (fun s _ z hz zr=>read s z (sub hz) zr) n []

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_mixed_parameter_and_spacetime_word_of_one_smooth_physical_reflection_defect_flat_in_space_for_each_parameter_is_itself_spatially_flat
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_physical_raw_smooth_reflection_defect_has_an_arbitrary_normal_power_even_after_any_mixed_deformation_and_spacetime_word_on_the_same_compact_angle_ball
