import C30RSeatEndsTheActualStationaryErnstFamilyOfAnOriginalFiniteHorizonRoomHasOneCommonOpenReflectionExtensionForAllParametersBeforeTakingAnyOppositePhysicalLimit
import C30RSeatEndsAgreementOfTheActualClosedPhysicalQuadrantWithItsSmoothReflectedTensorForcesFlatnessOfEveryOriginalSpatialDerivativeOfTheSameReflectionDefectAtTheTrueAxisR2
import C30RSeatEndsOneCompactFamilyOfGenuineSpacetimeTensorsWhoseWholeNormalDefectVanishesOnTheZeroSectionHasOneArbitraryOrderRadialGainForEveryActualSpacetimeWord
import C30RSeatEndsTheGenuineAngularReflectionBlendPreservesEveryOrderOfFlatnessOfAllSpacetimeWordsUniformlyOverTheOriginalCompactParameterFamily
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Metric Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
private theorem coincidentAtBoundary {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S] [T2Space S]
    (U O : Set M) (Oo : IsOpen O) (p : M) (pU : p∈closure U) (pO : p∈O)
    (f g : M→S) (fc : ContinuousOn f O) (gc : ContinuousOn g O) (same : EqOn f g (U∩O)) :
    f p=g p := by
  let l := 𝓝[U] p
  let _ : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp pU
  have hO : ∀ᶠ x in l,x∈O := (nhdsWithin_le_nhds : l≤𝓝 p) (Oo.eventually_mem pO)
  have hU : ∀ᶠ x in l,x∈U := self_mem_nhdsWithin
  have E : f=ᶠ[l]g := (hU.and hO).mono (fun _ h=>same h)
  have ft : Tendsto f l (𝓝 (f p)) := (fc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  have gt : Tendsto g l (𝓝 (g p)) := (gc.continuousAt (Oo.mem_nhds pO)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (ft.congr' E) gt

private theorem incidentWords
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι→E) (I : List ι) (U : Set E) (uo : IsOpen U) (O : Opens E)
    (p : E) (hp : p∈O) (hu : p∈closure U)
    (f g : E→ℝ) (fs : ContDiffOn ℝ ∞ f O) (gs : ContDiffOn ℝ ∞ g O)
    (e : EqOn f g (U∩(O:Set E))) :
    actualFaceAxisWord a I f p=actualFaceAxisWord a I g p := by
  apply coincidentAtBoundary
    U (O:Set E) O.isOpen p hu hp _ _
    (actualFace_actualAxisWord_is_smooth a I O f fs).continuousOn
    (actualFace_actualAxisWord_is_smooth a I O g gs).continuousOn
  intro x hx
  exact (actualFace_axisWord_germ_congr a I (((uo.inter O.isOpen).eventually_mem hx).mono
    (fun _ hy=>e hy))).self_of_nhds

local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
private theorem the_original_and_its_true_reflected_extension_have_identical_full_spacetime_jets_where_their_literal_closed_positive_wedge_reaches_the_axis
 (G B:Cov2)(O:Opens E)(g:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)(b:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) O)
 (pos:∀z∈O,0≤z 0→0≤z 1→B z=G z)(x:E)(xo:x∈O)(zero:actualGraphNormalRadius x=0)(i j:Ix4)(I:List Ix4):
 actualFaceAxisWord actualFaceAmbientAxis I (fun z=>G z i j) x=actualFaceAxisWord actualFaceAmbientAxis I (fun z=>B z i j) x:=by
 let J:=actualFaceReflectLinear
 have fixed:J x=x:=actualFaceReflectLinear_fixes_axis x zero
 have zaxis(k:Ix4)(sk:actualGraphFaceMetricSign k=(-1:ℝ)):x k=0:=by
   have rr:=congrArg (fun w:E=>w k) fixed
   change actualFaceReflectLinear x k=x k at rr
   rw [actualFaceReflectLinear_slot,sk] at rr;linarith
 let R:= (O:Set E)∩{z:E|0<z 0 ∧ 0<z 1}
 have ro:IsOpen R:=O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have accum:x∈closure R:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room O O.isOpen x xo (zaxis 0 rfl).ge (zaxis 1 rfl).ge
 exact incidentWords actualFaceAmbientAxis I R ro O x xo accum (fun z=>G z i j) (fun z=>B z i j) (g i j) (b i j) (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (pos z hz.2 hz.1.2.1.le hz.1.2.2.le).symm)

theorem a_fixed_real_signed_receiving_room_of_the_canonical_family_controls_every_spacetime_derivative_of_its_reflection_error_to_any_order_uniformly_in_the_real_deformation_parameter
 (S:Set ℝ)(sc:IsCompact S)(O:Opens E)(g:ℝ→Cov2)
 (sm:∀s∈S,∀z∈O,∀i j,ContDiffAt ℝ ∞ (fun w:ℝ×E=>g w.1 w.2 i j) (s,z))
 (rev:MapsTo actualFaceReflectLinear O O)
 (bs:∀s∈S,∀i j,ContDiffOn ℝ ∞ (fun z=>actualFaceNullBlendedMetric (g s) z i j) O)
 (pos:∀s∈S,∀z∈O,0≤z 0→0≤z 1→actualFaceNullBlendedMetric (g s) z=g s z)
 (p:E)(po:p∈O)(axis:actualGraphNormalRadius p=0):
 ∃r>0,closedBall p r⊆O ∧ ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈S,∀z∈closedBall p r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>actualFaceNullBlendedMetric (g s) w i j-g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp O.isOpen p po
 let K:=closedBall p (r/2)
 have ko:K⊆O:=(closedBall_subset_ball (show r/2<r by linarith)).trans sub
 refine ⟨r/2,by positivity,ko,?_⟩
 intro n I i j
 let J:=actualFaceReflectLinear
 let h:ℝ→E→ℝ:=fun s z=>g s z i j-actualGraphFaceMetricPull (g s) z i j
 let c:=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j
 let shift:ℝ×E→ℝ×E:=fun w=>(w.1,J w.2)
 have dc:ContDiff ℝ ∞ shift:=contDiff_fst.prodMk (J.contDiff.comp contDiff_snd)
 have ch:∀s∈S,∀z∈O,ContDiffAt ℝ ∞ (fun w:ℝ×E=>h w.1 w.2) (s,z):=by
   intro s ss z zo
   let F:ℝ×E→ℝ:=fun w=>g w.1 w.2 i j
   have A:ContDiffAt ℝ ∞ F (s,z):=sm s ss z zo i j
   have B:ContDiffAt ℝ ∞ F (shift (s,z)):=sm s ss (J z) (rev zo) i j
   have C:ContDiffAt ℝ ∞ (fun w:ℝ×E=>F w-c*F (shift w)) (s,z):=A.sub (contDiffAt_const.mul (B.comp (s,z) dc.contDiffAt))
   have eq:(fun w:ℝ×E=>h w.1 w.2)=(fun w:ℝ×E=>F w-c*F (shift w)):=by
     funext w
     change _ - _ = _ - c*g w.1 (J w.2) i j
     rw [show J w.2=actualGraphSpacetimeFaceReflect w.2 from actualFaceReflectLinear_reads_same w.2]
     rfl
   exact eq.symm ▸ C
 have slice {F:ℝ→E→ℝ} {s:ℝ} (ss:s∈S)
     (smooth:∀q∈O,ContDiffAt ℝ ∞ (fun w:ℝ×E=>F w.1 w.2) (s,q)):ContDiffOn ℝ ∞ (F s) O:=by
   intro z zo
   let k:E→ℝ×E:=fun w=>(s,w)
   have ks:ContDiffAt ℝ ∞ k z:=(contDiff_const.prodMk contDiff_id).contDiffAt
   have gs:ContDiffAt ℝ ∞ (fun w:ℝ×E=>F w.1 w.2) (k z):=smooth z zo
   exact (gs.comp z ks).contDiffWithinAt
 have hs:∀s∈S,ContDiffOn ℝ ∞ (h s) O:=fun s ss=>slice ss (ch s ss)
 have gs(s:ℝ)(ss:s∈S)(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g s z i j) O:=
   slice (F:=fun t z=>g t z i j) ss (fun z hz=>sm s ss z hz i j)
 have allflat:=all_normal_radial_powers_of_every_spatial_and_two_normal_derivative_word_of_a_smooth_flat_family_on_a_true_compact_ball_are_uniform_over_the_whole_compact_parameter_family S sc h O K (isCompact_closedBall _ _) (convex_closedBall _ _) ko (actualFaceTangentialProjection_retains_axis_centered_ball p (r/2) axis) ch (by
   intro s ss z zk zz l
   exact the_original_signed_field_minus_its_true_two_normal_pullback_has_every_genuine_spacetime_derivative_zero_on_the_same_corner_of_that_reflected_room (g s) (actualFaceNullBlendedMetric (g s)) O rev (gs s ss) (bs s ss) (actualFaceNullBlendedMetric_invariant _) (pos s ss) z (ko zk) zz i j l)
 let χ:=fun z:E=>actualFaceNullAngularSwitch z-1
 have proj(z:E):χ (actualFaceNormalProjection z)=χ z:=by simp only [χ,actualFaceNullAngularSwitch_projection]
 have scale(a:ℝ)(ap:0<a)(z:E):χ (a • z)=χ z:=by simp only [χ,actualFaceNullAngularSwitch_scale a ap]
 have cs:ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet:=actualFaceNullAngularSwitch_smoothOn_positive.sub contDiffOn_const
 obtain ⟨L,Lp,bd⟩:=the_same_normal_angular_cutoff_costs_only_its_number_of_normal_derivatives_and_preserves_every_arbitrary_order_gain_of_the_whole_compact_physical_family S χ proj scale cs h O K ko hs allflat n I
 refine ⟨L,Lp,?_⟩
 intro s ss z zk
 let B:=actualFaceNullBlendedMetric (g s)
 have eq:(fun w=>B w i j-g s w i j)=(fun w=>χ w*h s w):=by
   funext w
   change actualGraphFaceMetricPull (g s) w i j+actualFaceNullAngularSwitch w*(g s w i j-actualGraphFaceMetricPull (g s) w i j)-g s w i j=(actualFaceNullAngularSwitch w-1)*(g s w i j-actualGraphFaceMetricPull (g s) w i j)
   ring
 by_cases zz:actualGraphNormalRadius z=0
 · have same:actualFaceAxisWord actualFaceAmbientAxis I (fun w=>B w i j-g s w i j) z=0:=by
     have agree:=the_original_and_its_true_reflected_extension_have_identical_full_spacetime_jets_where_their_literal_closed_positive_wedge_reaches_the_axis (g s) B O (gs s ss) (bs s ss) (pos s ss) z (ko zk) zz i j I
     rw [actualFace_axisWord_sub_same_chart actualFaceAmbientAxis I _ _ O (bs s ss i j) (gs s ss i j) (ko zk)]
     exact sub_eq_zero.mpr agree.symm
   change |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>B w i j-g s w i j) z|≤_
   rw [same,abs_zero]
   exact mul_nonneg Lp (pow_nonneg (Real.sqrt_nonneg _) _)
 · exact eq.symm ▸ (bd s ss z zk (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm zz)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_fixed_real_signed_receiving_room_of_the_canonical_family_controls_every_spacetime_derivative_of_its_reflection_error_to_any_order_uniformly_in_the_real_deformation_parameter
