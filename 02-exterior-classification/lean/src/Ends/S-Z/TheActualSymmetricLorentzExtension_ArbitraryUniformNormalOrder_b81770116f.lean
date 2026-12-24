import C30RSeatEndsTheSameCommonSignedFiniteFaceReflectionOfTheOriginalParameterFamilyPaysEverySpacetimeWordOfItsErrorToArbitraryOrderUniformlyAllTheWayToTheOriginalAxisR2
import C30RSeatEndsTheAngularlyBlendedAmbientMetricOfEachActualNondegenerateCornerHasASymmetricGenuineExtensionOnTheWholeSignedRoomAndKeepsEveryValueOnTheClosedPhysicalWedge
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Metric Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
private theorem nativeCoincidentAtBoundaryForBothSlots {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S] [T2Space S]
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

private theorem nativeIncidentWordsForBothSlots
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι→E) (I : List ι) (U : Set E) (uo : IsOpen U) (O : Opens E)
    (p : E) (hp : p∈O) (hu : p∈closure U)
    (f g : E→ℝ) (fs : ContDiffOn ℝ ∞ f O) (gs : ContDiffOn ℝ ∞ g O)
    (e : EqOn f g (U∩(O:Set E))) :
    actualFaceAxisWord a I f p=actualFaceAxisWord a I g p := by
  apply nativeCoincidentAtBoundaryForBothSlots
    U (O:Set E) O.isOpen p hu hp _ _
    (actualFace_actualAxisWord_is_smooth a I O f fs).continuousOn
    (actualFace_actualAxisWord_is_smooth a I O g gs).continuousOn
  intro x hx
  exact (actualFace_axisWord_germ_congr a I (((uo.inter O.isOpen).eventually_mem hx).mono
    (fun _ hy=>e hy))).self_of_nhds

local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
private theorem sameTruePhysicalClosedQuadrantJetAtTheAxis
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
 exact nativeIncidentWordsForBothSlots actualFaceAmbientAxis I R ro O x xo accum (fun z=>G z i j) (fun z=>B z i j) (g i j) (b i j) (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (pos z hz.2 hz.1.2.1.le hz.1.2.2.le).symm)

private theorem trueSymmetricProjectionCommutesWithTheOriginalAngularBlend (A:Cov2):
 actualFaceNullBlendedMetric (originalFiniteFaceSymmetricRecord A)=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A):=by
 funext z;ext i j
 let v:=actualGraphSpacetimeFaceReflect z
 let k:=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j
 let l:=actualGraphFaceMetricSign j*actualGraphFaceMetricSign i
 let q:=actualFaceNullAngularSwitch z
 change k*((A v i j+A v j i)/2)+q*((A z i j+A z j i)/2-k*((A v i j+A v j i)/2))=
   ((k*A v i j+q*(A z i j-k*A v i j))+(l*A v j i+q*(A z j i-l*A v j i)))/2
 rw [show l=k from mul_comm _ _];ring

theorem the_symmetric_signed_lorentz_extension_itself_keeps_all_spacetime_words_of_the_actual_original_physical_parameter_family_to_arbitrary_uniform_radial_order
 (S:Set ℝ)(sc:IsCompact S)(O:Opens E)(g:ℝ→Cov2)
 (sm:∀s∈S,∀z∈O,∀i j,ContDiffAt ℝ ∞ (fun w:ℝ×E=>g w.1 w.2 i j) (s,z))
 (rev:MapsTo actualFaceReflectLinear O O)
 (model:∀s∈S,let Q:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
    (∀i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) O) ∧
    (∀z,(Q z).transpose=Q z) ∧ ∀z∈O,0≤z 0→0≤z 1→Q z=g s z)
 (p:E)(po:p∈O)(axis:actualGraphNormalRadius p=0):
 ∃r>0,closedBall p r⊆O ∧ ∀(n:ℕ)(I:List Ix4)(i j:Ix4),∃L≥0,∀s∈S,∀z∈closedBall p r,
 |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s)) w i j-g s w i j) z|≤L*(actualGraphNormalRadius z)^n:=by
 classical
 let q:ℝ→Cov2:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 let b:ℝ→Cov2:=fun s=>originalFiniteFaceSymmetricRecord (g s)
 have comm(s:ℝ):actualFaceNullBlendedMetric (b s)=q s:=trueSymmetricProjectionCommutesWithTheOriginalAngularBlend (g s)
 have sb(s:ℝ)(ss:s∈S)(z:E)(zo:z∈O)(i j:Ix4):
   ContDiffAt ℝ ∞ (fun w:ℝ×E=>b w.1 w.2 i j) (s,z):=((sm s ss z zo i j).add (sm s ss z zo j i)).div_const 2
 have equal(s:ℝ)(ss:s∈S)(z:E)(zo:z∈O)(a:0≤z 0)(c:0≤z 1):b s z=g s z:=by
   let Q:=q s
   have e:Q z=g s z:=(model s ss).2.2 z zo a c
   have sy:(g s z).transpose=g s z:=e ▸ ((model s ss).2.1 z)
   ext i j
   have w:g s z j i=g s z i j:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) sy
   change (g s z i j+g s z j i)/2=g s z i j
   rw [w];ring
 obtain ⟨r,rp,sub,primary⟩:=a_fixed_real_signed_receiving_room_of_the_canonical_family_controls_every_spacetime_derivative_of_its_reflection_error_to_any_order_uniformly_in_the_real_deformation_parameter S sc O b sb rev
   (fun s ss i j=>by rw [comm];exact (model s ss).1 i j)
   (fun s ss z zo a c=>by rw [comm,equal s ss z zo a c];exact (model s ss).2.2 z zo a c)
   p po axis
 let K:=closedBall p r
 have slice {F:ℝ→E→ℝ}{s:ℝ}
   (u:∀z∈O,ContDiffAt ℝ ∞ (fun w:ℝ×E=>F w.1 w.2) (s,z)):ContDiffOn ℝ ∞ (F s) O:=by
   intro z zo
   let k:E→ℝ×E:=fun w=>(s,w)
   have ks:ContDiffAt ℝ ∞ k z:=(contDiff_const.prodMk contDiff_id).contDiffAt
   have gs:ContDiffAt ℝ ∞ (fun w:ℝ×E=>F w.1 w.2) (k z):=u z zo
   exact (gs.comp z ks).contDiffWithinAt
 have gs(s:ℝ)(ss:s∈S)(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>g s z i j) O:=
   slice (F:=fun s z=>g s z i j) (fun z hz=>sm s ss z hz i j)
 have bs(s:ℝ)(ss:s∈S)(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>b s z i j) O:=
   slice (F:=fun s z=>b s z i j) (fun z hz=>sb s ss z hz i j)
 refine ⟨r,rp,sub,?_⟩
 intro n I i j
 let f:ℝ→E→ℝ:=fun s z=>g s z i j-b s z i j
 have fc(s:ℝ)(ss:s∈S)(z:E)(zo:z∈O):ContDiffAt ℝ ∞ (fun w:ℝ×E=>f w.1 w.2) (s,z):=(sm s ss z zo i j).sub (sb s ss z zo i j)
 have flat(s:ℝ)(ss:s∈S)(z:E)(zk:z∈K)(zz:actualGraphNormalRadius z=0)(L:List Ix4):
   actualFaceAxisWord actualFaceAmbientAxis L (f s) z=0:=by
   change actualFaceAxisWord actualFaceAmbientAxis L (fun w=>g s w i j-b s w i j) z=0
   rw [actualFace_axisWord_sub_same_chart actualFaceAmbientAxis L _ _ O (gs s ss i j) (bs s ss i j) (sub zk)]
   exact sub_eq_zero.mpr (sameTruePhysicalClosedQuadrantJetAtTheAxis (g s) (b s) O (gs s ss) (bs s ss) (equal s ss) z (sub zk) zz i j L)
 obtain ⟨C,Cp,cor⟩:=all_normal_radial_powers_of_every_spatial_and_two_normal_derivative_word_of_a_smooth_flat_family_on_a_true_compact_ball_are_uniform_over_the_whole_compact_parameter_family S sc f O K (isCompact_closedBall _ _) (convex_closedBall _ _) sub (actualFaceTangentialProjection_retains_axis_centered_ball p r axis) fc flat n I
 obtain ⟨B,Bp,bd⟩:=primary n I i j
 refine ⟨B+C,add_nonneg Bp Cp,?_⟩
 intro s ss z zk
 have qr:=bd s ss z zk
 rw [comm s] at qr
 let v:E→ℝ:=fun w=>q s w i j-b s w i j
 have vs:ContDiffOn ℝ ∞ v O:=((model s ss).1 i j).sub (bs s ss i j)
 have fs:ContDiffOn ℝ ∞ (f s) O:=(gs s ss i j).sub (bs s ss i j)
 have eq:(fun w=>q s w i j-g s w i j)=(fun w=>v w-f s w):=by funext w;dsimp [v,f];ring
 change |actualFaceAxisWord actualFaceAmbientAxis I (fun w=>q s w i j-g s w i j) z|≤_
 rw [eq,actualFace_axisWord_sub_same_chart actualFaceAmbientAxis I _ _ O vs fs (sub zk)]
 exact (abs_sub _ _).trans ((add_le_add qr (cor s ss z zk)).trans_eq (add_mul _ _ _).symm)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_symmetric_signed_lorentz_extension_itself_keeps_all_spacetime_words_of_the_actual_original_physical_parameter_family_to_arbitrary_uniform_radial_order
