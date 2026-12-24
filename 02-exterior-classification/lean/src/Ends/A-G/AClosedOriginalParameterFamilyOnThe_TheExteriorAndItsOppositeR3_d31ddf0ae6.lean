import C30RSeatEndsEveryCompactFamilyOfActualTwoNormalMetricsHasOneFullSignedLorentzRoomForItsDirectionBlendByTakingTheOriginalParameterAndAllPossibleCutoffWeightsTogetherR3
import C30RSeatEndsTheOriginalCanonicalStationaryFiniteFaceFamilyHasOneOppositeQuadrantReflectionWithUniformAllOrderAgreementOfEveryTrueSpacetimeJetAtEveryAngularMarkInItsSameReceivingRoomR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Metric Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


private theorem symPartOnTheChosenSignedRoom
 (B G:Cov2)(O:Opens E)
 (S:∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (O:Set E))
 (inv:actualGraphFaceMetricPull B=B)
 (closed:∀z∈(O:Set E),0≤z 0→0≤z 1→B z=G z)
 (sym:∀z∈(O:Set E),0<z 0→0<z 1→(G z).transpose=G z):
 let Q:=originalFiniteFaceSymmetricRecord B
 (∀z,(Q z).transpose=Q z) ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>Q z i j) (O:Set E)) ∧
 actualGraphFaceMetricPull Q=Q ∧ ∀z∈(O:Set E),0≤z 0→0≤z 1→Q z=G z:=by
 classical
 intro Q
 refine ⟨fun z=>?_,fun i j=>((S i j).add (S j i)).div_const 2,?_,?_⟩
 · ext i j;change (B z j i+B z i j)/2=(B z i j+B z j i)/2;ring
 · funext z;ext i j
   have read(i j:Ix4):actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*B (actualGraphSpacetimeFaceReflect z) i j=B z i j:=
     congrArg (fun T:Cov2=>T z i j) inv
   have h:=read j i;rw [mul_comm (actualGraphFaceMetricSign j) (actualGraphFaceMetricSign i)] at h
   change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*((B (actualGraphSpacetimeFaceReflect z) i j+B (actualGraphSpacetimeFaceReflect z) j i)/2)=(B z i j+B z j i)/2
   rw [←read i j,←h];ring
 · intro z hz z0 z1
   let U:=(O:Set E)∩{z:E|0<z 0∧0<z 1}
   have near:z∈closure U:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room (O:Set E) O.isOpen z hz z0 z1
   letI:(𝓝[U] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp near
   have inc:∀ᶠ w in 𝓝[U] z,w∈U:=self_mem_nhdsWithin
   have eq(i j:Ix4):B z i j=B z j i:=by
     have tc(a b:Ix4):Tendsto (fun w=>B w a b) (𝓝[U] z) (𝓝 (B z a b)):=((S a b).contDiffAt (O.isOpen.mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
     apply tendsto_nhds_unique_of_eventuallyEq (tc i j) (tc j i)
     filter_upwards [inc] with w hw
     have g:=closed w hw.1 hw.2.1.le hw.2.2.le
     have h:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m j i) (sym w hw.1 hw.2.1 hw.2.2)
     change B w i j=B w j i
     rw [g]
     exact h
   have val:=closed z hz z0 z1
   ext i j
   change (B z i j+B z j i)/2=G z i j
   rw [←eq i j,←val];ring

theorem the_already_selected_physical_finite_face_angular_readers_of_the_canonical_family_own_a_common_smooth_symmetric_lorentzian_extension_on_one_actual_reflected_neighborhood_of_the_exact_same_angular_point
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)(X:E→M)
 (g:ℝ→Cov2)(O:Opens E)(p:E)(po:p∈O)(zero:actualGraphNormalRadius p=0)
 (sm:∀s∈Icc (0:ℝ) 1,∀q∈O,∀i j,ContDiffAt ℝ ∞ (fun w:ℝ×E=>g w.1 w.2 i j) (s,q))
 (B:∀s∈Icc (0:ℝ) 1,let F:=actualFaceNullBlendedMetric (g s)
    (∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) O) ∧ actualGraphFaceMetricPull F=F ∧
    (∀z∈O,0≤z 0→0≤z 1→F z=g s z) ∧
    ∀z∈O,0<z 0→0<z 1→F z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z)
 (axis:∀s∈Icc (0:ℝ) 1,(g s p).transpose=g s p ∧ actualGraphFaceMetricPull (g s) p=g s p ∧ originalFiniteFaceLorentzInertia (g s p)):
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀s∈Icc (0:ℝ) 1,let L:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 (∀i j,ContDiffOn ℝ ∞ (fun z=>L z i j) U) ∧ (∀z,(L z).transpose=L z) ∧ actualGraphFaceMetricPull L=L ∧
 (∀z∈U,originalFiniteFaceLorentzInertia (L z)) ∧ (∀z∈U,0≤z 0→0≤z 1→L z=g s z) ∧
 (∀z∈U,0<z 0→0<z 1→L z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z) ∧
 (∀z∈U,z 0≤0→z 1≤0→∀i j,L z i j=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*g s (actualFaceReflectLinear z) i j):=by
 classical
 obtain ⟨U,pu,sub,rev,good⟩:=the_whole_compact_family_of_genuine_signed_metrics_has_one_smaller_opposite_invariant_lorentzian_room_when_its_common_axis_block_has_the_original_physical_inertia (Icc (0:ℝ) 1) isCompact_Icc g O p po zero (fun s hs z hz k l=>(sm s hs z hz k l).continuousAt) axis
 refine ⟨U,pu,sub,rev,?_⟩
 intro s ss L
 let B₀:=actualFaceNullBlendedMetric (g s)
 obtain ⟨bb,bi,bc,bp⟩:=B s ss
 have sy(z:E)(hz:z∈O)(a:0<z 0)(b:0<z 1):(g s z).transpose=g s z:=by
   rw [←bc z hz a.le b.le,bp z hz a b]
   ext i j
   let v:=mfderiv STModel STModel X z (eAxis i)
   let w:=mfderiv STModel STModel X z (eAxis j)
   change c30rGlobalSharpTensor Qe s (X z) w v=c30rGlobalSharpTensor Qe s (X z) v w
   rw [c30rGlobalSharpEval,c30rGlobalSharpEval,H.norm_original_g_is_symmetric_at_physical_tangents (X z) w v]
   ring
 obtain ⟨asymm,sc,ri,read⟩:=symPartOnTheChosenSignedRoom B₀ (g s) O bb bi bc sy
 refine ⟨fun i j=>(sc i j).mono sub,asymm,ri,good s ss,fun z hz=>read z (sub hz),?_,?_⟩
 · intro z hz a b
   exact (read z (sub hz) a.le b.le).trans ((bc z (sub hz) a.le b.le).symm.trans (bp z (sub hz) a b))
 · intro z hz z0 z1 i j
   have a:0≤actualFaceReflectLinear z 0:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 0;linarith
   have b:0≤actualFaceReflectLinear z 1:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 1;linarith
   have pe:=congrArg (fun V:Cov2=>V z i j) ri
   change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*L (actualGraphSpacetimeFaceReflect z) i j=L z i j at pe
   rw [←actualFaceReflectLinear_reads_same] at pe
   exact pe.symm.trans (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*m i j) (read _ (sub (rev hz)) a b))

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_already_selected_physical_finite_face_angular_readers_of_the_canonical_family_own_a_common_smooth_symmetric_lorentzian_extension_on_one_actual_reflected_neighborhood_of_the_exact_same_angular_point
