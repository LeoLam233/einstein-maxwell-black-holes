import C30RTod6EveryFiniteJetOfTheSameTrueOriginalPhysicalRindlerBlowupIsUniformOnItsWholeCompactAngularAndSpacetimeWindow
import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×(ℝ×Ω))
local notation "Y" => (P×E)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- Point-local (including at either end of a closed physical parameter interval).
Only C¹ is needed on a varying neighborhood to identify the true fibre derivative. -/
private theorem tod6_canonical_fibre_derivative_at
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (f:V×E→ℝ)(p:V×E)(v:E)(sm:ContDiffAt ℝ ∞ f p):
 ContDiffAt ℝ ∞ (fun z:V×E=>normActualOrdinaryPartial (fun w=>f (z.1,w)) v z.2) p:=by
 have df:ContDiffAt ℝ ∞ (fun q:V×E=>fderiv ℝ f q (0,v)) p:=
  (sm.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
 have one:ContDiffAt ℝ 1 f p:=sm.of_le (by simp)
 have ev:∀ᶠ q in 𝓝 p,ContDiffAt ℝ 1 f q:=one.eventually (by simp)
 apply df.congr_of_eventuallyEq
 filter_upwards [ev] with q cq
 let j:E→V×E:=fun w=>(q.1,w)
 have J:HasFDerivAt j (ContinuousLinearMap.inr ℝ V E) q.2:=(hasFDerivAt_const (c:=q.1) q.2).prodMk (hasFDerivAt_id q.2)
 have D:HasFDerivAt f (fderiv ℝ f (j q.2)) (j q.2):=(cq.differentiableAt (by simp)).hasFDerivAt
 change fderiv ℝ (f∘j) q.2 v=(fderiv ℝ f q) (0,v)
 exact congrArg (fun A:E→L[ℝ]ℝ=>A v) (D.comp q.2 J).fderiv

private theorem tod6_canonical_fibre_word_at {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (f:V×E→ℝ)(p:V×E)(sm:ContDiffAt ℝ ∞ f p)(n:ℕ)(I:Fin n→Ix4):
 ContDiffAt ℝ ∞ (fun z:V×E=>c30rTod6OriginalZoomCoordinateWord (fun w=>f (z.1,w)) n I z.2) p:=by
 induction n with
 | zero=>exact sm
 | succ n ih=>exact tod6_canonical_fibre_derivative_at _ p (eAxis (I 0)) (ih (fun i=>I i.succ))

private theorem tod6_canonical_coordinate_word_is_local
 {f g:E→ℝ}(n:ℕ)(I:Fin n→Ix4)(z:E)(eq:f=ᶠ[𝓝 z]g):
 c30rTod6OriginalZoomCoordinateWord f n I z=c30rTod6OriginalZoomCoordinateWord g n I z:=by
 induction n generalizing z with
 | zero=>exact eq.self_of_nhds
 | succ n ih=>
   have h:c30rTod6OriginalZoomCoordinateWord f n (fun i=>I i.succ)=ᶠ[𝓝 z]
     c30rTod6OriginalZoomCoordinateWord g n (fun i=>I i.succ):=
     eq.eventually_nhds.mono (fun z q=>ih (fun i=>I i.succ) z q)
   exact congrArg (fun A:E→L[ℝ]ℝ=>A (eAxis (I 0))) h.fderiv_eq

private theorem tod6_canonical_coordinate_bank_on_compact
 {V ι:Type*}[TopologicalSpace V][Fintype ι](K:Set V)(kc:IsCompact K)(f:ι→V→ℝ)
 (sm:∀i,ContinuousOn (f i) K):∃B≥0,∀i x,x∈K→|f i x|≤B:=by
 classical
 by_cases ne:K.Nonempty
 · have get(i:ι):∃a≥0,∀x∈K,|f i x|≤a:=by
    obtain ⟨y,hy,bt⟩:=kc.exists_isMaxOn ne (sm i).abs
    exact ⟨|f i y|,abs_nonneg _,fun _ h=>bt h⟩
   choose a ap ab using get
   exact ⟨∑i,a i,Finset.sum_nonneg (fun i _=>ap i),fun i x h=>(ab i x h).trans (Finset.single_le_sum (fun j _=>ap j) (Finset.mem_univ i))⟩
 · exact ⟨0,le_rfl,fun _ x h=>(ne ⟨x,h⟩).elim⟩

private theorem tod6_canonical_positive_location (μ ν κ ε:ℝ)(a:Ω)(z:E)(mp:0<μ)(np:0<ν)(ep:0<ε)(zp:0<axisRead 1 z):
 let f:=c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ ν κ z
 0<f 0 ∧ 0<f 1:=by
 intro f
 have a0:0<ε*(μ*axisRead 1 z*Real.exp (κ*axisRead 0 z)):=mul_pos ep (mul_pos (mul_pos mp zp) (Real.exp_pos _))
 have a1:0<ε*(ν*axisRead 1 z*Real.exp (-(κ*axisRead 0 z))):=mul_pos ep (mul_pos (mul_pos np zp) (Real.exp_pos _))
 constructor
 · simpa [f,c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using a0
 · simpa [f,c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using a1

private theorem tod6_canonical_param_joint_at (g:ℝ→Cov2)(O:Opens E)(μ ν κ:ℝ)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x)):
 let loc:Y→E:=fun q=>c30rTod5LiftArmScreen q.1.2.2+q.1.2.1 • actualTwoRatioRindlerShape μ ν κ q.2
 let G:=fun (s:ℝ)=>c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ
 ContDiff ℝ ∞ loc ∧ ∀q:Y,q.1.1∈Icc (0:ℝ) 1→loc q∈O→∀i j,ContDiffAt ℝ ∞ (fun h:Y=>G h.1.1 h.1.2 h.2 i j) q:=by
 intro loc G
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have as:ContDiff ℝ ∞ c30rTod5LiftArmScreen:=by
  change ContDiff ℝ ∞ (fun a:Ω=>a.1 • eAxis 2+a.2 • eAxis 3)
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
 have ls:ContDiff ℝ ∞ loc:=(as.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).add
   ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).smul (ps.comp contDiff_snd))
 refine ⟨ls,?_⟩
 intro q hs ho i j
 let tr:Y→ℝ×E:=fun h=>(h.1.1,loc h)
 have ts:ContDiff ℝ ∞ tr:=(contDiff_fst.comp contDiff_fst).prodMk ls
 have raw(k l:Ix4):ContDiffAt ℝ ∞ (fun h:Y=>g h.1.1 (loc h) k l) q:=
  by
   change ContDiffAt ℝ ∞ ((fun a:ℝ×E=>g a.1 a.2 k l) ∘ tr) q
   have gg:ContDiffAt ℝ ∞ (fun a:ℝ×E=>g a.1 a.2 k l) (tr q):=sm q.1.1 hs (loc q) ho k l
   exact gg.comp q ts.contDiffAt
 have jac(k l:Ix4):ContDiff ℝ ∞ (fun h:Y=>normalizedRindlerShapeJacobian ψ h.2 k l):=by
  have col:ContDiff ℝ ∞ (fun z:E=>fderiv ℝ ψ z (eAxis l)):=(ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  exact (axisRead k).contDiff.comp (col.comp contDiff_snd)
 change ContDiffAt ℝ ∞ (fun h:Y=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ h.2 l i*g h.1.1 (loc h) l k)*normalizedRindlerShapeJacobian ψ h.2 k j) q
 exact ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(jac l i).contDiffAt.mul (raw l k))).mul (jac k j).contDiffAt)

private theorem tod6_canonical_common_width (O:Opens E)(μ ν κ:ℝ)(K:Set Ω)(Z:Set E)
 (kc:IsCompact K)(zc:IsCompact Z)(foot:∀a∈K,c30rTod5LiftArmScreen a∈O):
 ∃d>0,∀e∈Icc (0:ℝ) d,∀a∈K,∀z∈Z,c30rTod5LiftArmScreen a+e • actualTwoRatioRindlerShape μ ν κ z∈O:=by
 let loc:((ℝ×Ω)×E)→E:=fun u=>c30rTod5LiftArmScreen u.1.2+u.1.1 • actualTwoRatioRindlerShape μ ν κ u.2
 have con:Continuous loc:=(tod6_zoom_regular_joint_jet (fun _=>0) O μ ν κ (fun _ _=>contDiffOn_const)).1
 let F:ℝ×(Ω×E)→((ℝ×Ω)×E):=fun q=>((q.1,q.2.1),q.2.2)
 have cf:Continuous F:=(continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
 let V:=loc ⁻¹' (O:Set E)
 have vo:IsOpen V:=O.isOpen.preimage con
 have all:({0}:Set ℝ)×ˢ(K×ˢZ)⊆F ⁻¹' V:=by
  rintro ⟨t,a,z⟩ ⟨h,ha,hz⟩
  have et:t=0:=h
  subst t
  change c30rTod5LiftArmScreen a+(0:ℝ) • actualTwoRatioRindlerShape μ ν κ z∈O
  simpa only [zero_smul,add_zero] using foot a ha
 obtain ⟨I,W,io,_,ic,wc,inc⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (kc.prod zc) (vo.preimage cf) all
 have zI:(0:ℝ)∈I:=ic (Set.mem_singleton 0)
 obtain ⟨r,rp,rI⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds zI)
 refine ⟨r/2,half_pos rp,?_⟩
 intro e he a ha z hz
 have hi:e∈I:=rI (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg he.1];exact he.2.trans_lt (half_lt_self rp))
 exact inc (show (e,(a,z))∈I×ˢW from ⟨hi,wc ⟨ha,hz⟩⟩)

private theorem tod6_canonical_material_germ (X:E→M)(h:MetricField M)(g:Cov2)(O:Opens E)(μ ν κ e:ℝ)(a:Ω)(mp:0<μ)(np:0<ν)(ep:0<e)
 (real:∀q∈O,0<q 0→0<q 1→g q=restMassActualNativeSpacetimeTensorPull X h q):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun q:E=>c30rTod5LiftArmScreen a+e • ψ q
 EqOn (c30rTod6OriginalPhysicalPositiveZoom X h μ ν κ e a) (c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (e,a)) (f ⁻¹' (O:Set E) ∩ {q:E|0<axisRead 1 q}):=by
 intro ψ f z hz
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 obtain ⟨pa,pb⟩:=tod6_canonical_positive_location μ ν κ e a z mp np ep hz.2
 let J:=normalizedRindlerShapeJacobian f z
 let pull:=fun m:Matrix Ix4 Ix4 ℝ=>(e⁻¹^2) • (J.transpose*m*J)
 have eq:restMassActualNativeSpacetimeTensorPull X h (f z)=g (f z):=(real (f z) hz.1 pa pb).symm
 change pull (restMassActualNativeSpacetimeTensorPull X h (f z))=_
 apply (congrArg pull eq).trans
 exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius g ψ (c30rTod5LiftArmScreen a) z e ep.ne' (ps.contDiffAt.differentiableAt (by simp))

/-- Real canonical spacetime metric, not a frozen model. The scale and prices are
uniform simultaneously in s∈[0,1], all physical angular feet, and the compact
positive spacetime window. On the physical room the signed metric equals the
actual coordinate pull; its mixed parameter/spacetime smoothness is also retained. -/
def c30rTod6UniformActualSharpRindlerJets
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν:ℝ)(K:Set Ω)(Z:Set E):Prop:=
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun (e:ℝ)(a:Ω)(q:E)=>c30rTod5LiftArmScreen a+e • ψ q
 let physical:=fun (s e:ℝ)(a:Ω)=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ e a
 let signed:=fun (s e:ℝ)(a:Ω)=>c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (e,a)
 ∃d>0,∀n:ℕ,∃B≥0,∀e∈Ioc (0:ℝ) d,∀a∈K,
 let W:=f e a ⁻¹' (O:Set E) ∩ {z:E|0<axisRead 1 z}
 IsOpen W ∧ Z⊆W ∧ (∀z∈W,X (f e a z)∈H.outside) ∧
 (∀s∈Icc (0:ℝ) 1,EqOn (physical s e a) (signed s e a) W) ∧
 ∀s∈Icc (0:ℝ) 1,∀z∈Z,
 (∀i j:Ix4,ContDiffWithinAt ℝ ∞ (fun q:ℝ×E=>physical q.1 e a q.2 i j) (Icc (0:ℝ) 1×ˢ(univ:Set E)) (s,z)) ∧
 ∀m:Fin (n+1),∀I:Fin m.val→Ix4,∀i j:Ix4,
  |c30rTod6OriginalZoomCoordinateWord (fun q=>physical s e a q i j) m.val I z|≤B

private theorem tod6_all_original_sharp_jets_on_a_real_marked_positive_room
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν:ℝ)(K:Set Ω)(Z:Set E)
 (mp:0<μ)(np:0<ν)(kc:IsCompact K)(zc:IsCompact Z)(foot:∀a∈K,c30rTod5LiftArmScreen a∈O)(pos:∀z∈Z,0<axisRead 1 z)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (inD:∀z∈O,0<z 0→0<z 1→X z∈H.outside)
 (real:∀s∈Icc (0:ℝ) 1,∀x∈O,0<x 0→0<x 1→g s x=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) x):
 c30rTod6UniformActualSharpRindlerJets H Q X g O κ μ ν K Z:=by
 classical
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun (e:ℝ)(a:Ω)(z:E)=>c30rTod5LiftArmScreen a+e • ψ z
 let physical:=fun (s e:ℝ)(a:Ω)=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ e a
 let signed:=fun (s e:ℝ)(a:Ω)=>c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (e,a)
 let loc:Y→E:=fun q=>f q.1.2.1 q.1.2.2 q.2
 obtain ⟨d,dp,width⟩:=tod6_canonical_common_width O μ ν κ K Z kc zc foot
 obtain ⟨ls,raw⟩:=tod6_canonical_param_joint_at g O μ ν κ sm
 let V:Set Y:=(Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) d ×ˢ K))×ˢZ
 have vc:IsCompact V:=(isCompact_Icc.prod (isCompact_Icc.prod kc)).prod zc
 have rjet(i j:Ix4)(q:Y)(hq:q∈V):ContDiffAt ℝ ∞ (fun u:Y=>signed u.1.1 u.1.2.1 u.1.2.2 u.2 i j) q:=
  raw q hq.1.1 (width q.1.2.1 hq.1.2.1 q.1.2.2 hq.1.2.2 q.2 hq.2) i j
 refine ⟨d,dp,?_⟩;intro n
 let Id:=(Σm:Fin (n+1),Fin m.val→Ix4)×Ix4×Ix4
 let bank:=fun (b:Id)(q:Y)=>c30rTod6OriginalZoomCoordinateWord (fun z=>signed q.1.1 q.1.2.1 q.1.2.2 z b.2.1 b.2.2) b.1.1.val b.1.2 q.2
 have cs(b:Id):ContinuousOn (bank b) V:=by
  intro q hq
  exact (tod6_canonical_fibre_word_at (fun u:Y=>signed u.1.1 u.1.2.1 u.1.2.2 u.2 b.2.1 b.2.2) q (rjet _ _ q hq) b.1.1.val b.1.2).continuousAt.continuousWithinAt
 obtain ⟨B,bp,bound⟩:=tod6_canonical_coordinate_bank_on_compact V vc bank cs
 refine ⟨B,bp,?_⟩
 intro e he a ha W
 have fc:Continuous (f e a):=continuous_const.add ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.continuous.const_smul e)
 have wo:IsOpen W:=(O.isOpen.preimage fc).inter (isOpen_Ioi.preimage (axisRead 1).continuous)
 have zw:Z⊆W:=fun z hz=>⟨width e ⟨he.1.le,he.2⟩ a ha z hz,pos z hz⟩
 have eq(s:ℝ)(hs:s∈Icc (0:ℝ) 1):EqOn (physical s e a) (signed s e a) W:=
  tod6_canonical_material_germ X (c30rGlobalSharpTensor Q s) (g s) O μ ν κ e a mp np he.1 (real s hs)
 refine ⟨wo,zw,?_,eq,?_⟩
 · intro z hz;obtain ⟨pa,pb⟩:=tod6_canonical_positive_location μ ν κ e a z mp np he.1 hz.2;exact inD _ hz.1 pa pb
 · intro s hs z hz
   let p:Y:=((s,(e,a)),z)
   have pm:p∈V:=⟨⟨hs,⟨⟨he.1.le,he.2⟩,ha⟩⟩,hz⟩
   have near:∀ᶠ z' in 𝓝 z,z'∈W:=wo.mem_nhds (zw hz)
   constructor
   · intro i j
     let toY:ℝ×E→Y:=fun q=>((q.1,(e,a)),q.2)
     have ty:ContDiff ℝ ∞ toY:=(contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
     have ss:ContDiffAt ℝ ∞ (fun q:ℝ×E=>signed q.1 e a q.2 i j) (s,z):=by
      change ContDiffAt ℝ ∞ ((fun u:Y=>signed u.1.1 u.1.2.1 u.1.2.2 u.2 i j) ∘ toY) (s,z)
      have gg:ContDiffAt ℝ ∞ (fun u:Y=>signed u.1.1 u.1.2.1 u.1.2.2 u.2 i j) (toY (s,z)):=rjet i j p pm
      exact gg.comp (s,z) ty.contDiffAt
     have nearAll:∀ᶠ q:ℝ×E in 𝓝 (s,z),q.2∈W:=(continuous_snd.continuousAt : ContinuousAt Prod.snd (s,z)) near
     have eqnear:∀ᶠ q:ℝ×E in 𝓝[Icc (0:ℝ) 1×ˢ(univ:Set E)] (s,z),q.2∈W:=mem_nhdsWithin_of_mem_nhds nearAll
     apply ss.contDiffWithinAt.congr_of_eventuallyEq
     · filter_upwards [self_mem_nhdsWithin,eqnear] with q hq qw
       exact congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (eq q.1 hq.1 qw)
     · exact congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (eq s hs (zw hz))
   · intro k I i j
     have vals:(fun t=>physical s e a t i j)=ᶠ[𝓝 z](fun t=>signed s e a t i j):=near.mono (fun t ht=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) (eq s hs ht))
     calc
      _=|c30rTod6OriginalZoomCoordinateWord (fun t=>signed s e a t i j) k.val I z|:=congrArg (fun x:ℝ=>|x|) (tod6_canonical_coordinate_word_is_local k.val I z vals)
      _≤B:=bound (⟨⟨k,I⟩,i,j⟩:Id) p pm

private theorem tod6_canonical_written_foot_is_its_real_spatial_screen (x:E)(a:x 0=0)(b:x 1=0):
 c30rTod5LiftArmScreen (x 2,x 3)=x:=by
 apply PiLp.ext;intro k;fin_cases k <;> simp [c30rTod5LiftArmScreen,eAxis,a,b]

private theorem tod6_canonical_foot_in_actual_signed_open (K:Set E)(O:Opens E)(d:ℝ)(dp:0<d)
 (axis:∀p∈K,p 0=0∧p 1=0)(owned:∀p∈K,∀r∈Icc (0:ℝ) d,p+r • (eAxis 0+eAxis 1)∈O):
 ∀a∈(fun x:E=>(x 2,x 3)) '' K,c30rTod5LiftArmScreen a∈O:=by
 rintro _ ⟨p,hp,rfl⟩
 rw [tod6_canonical_written_foot_is_its_real_spatial_screen p (axis p hp).1 (axis p hp).2]
 simpa only [zero_smul,add_zero] using owned p hp 0 ⟨le_rfl,dp.le⟩

theorem c30rTod6_the_entire_actual_canonical_family_of_a_mixed_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y₀:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y₀ κ i}(W:OriginalCountedSignedSharpRindlerRoom Q adm A)
 (μ ν:ℝ)(mp:0<μ)(np:0<ν)(Z:Set E)(zc:IsCompact Z)(zp:∀z∈Z,0<axisRead 1 z):
 c30rTod6UniformActualSharpRindlerJets H Q A.X W.g W.O κ μ ν ((fun x:E=>(x 2,x 3)) '' W.K) Z:=by
 have proj:Continuous (fun x:E=>(x 2,x 3)):= (axisRead 2).continuous.prodMk (axisRead 3).continuous
 exact tod6_all_original_sharp_jets_on_a_real_marked_positive_room H Q A.X W.g W.O κ μ ν _ Z mp np (W.compact_foot.image proj) zc
  (tod6_canonical_foot_in_actual_signed_open W.K W.O W.d W.pos W.origin W.inside) zp W.signed
  (fun q h a b=>(A.positive_room q (W.domain h) a b).2.1) W.physical

theorem c30rTod6_the_entire_actual_canonical_family_of_an_ordinary_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}{A:ActualNativeGaussianFermiWriter H J κ T i}(W:OriginalCountedSignedSharpOrdinaryRoom Q adm A)
 (μ ν:ℝ)(mp:0<μ)(np:0<ν)(Z:Set E)(zc:IsCompact Z)(zp:∀z∈Z,0<axisRead 1 z):
 c30rTod6UniformActualSharpRindlerJets H Q (actualArmSpacetimeRead J κ i) W.g W.O κ μ ν ((fun x:E=>(x 2,x 3)) '' W.K) Z:=by
 have proj:Continuous (fun x:E=>(x 2,x 3)):= (axisRead 2).continuous.prodMk (axisRead 3).continuous
 exact tod6_all_original_sharp_jets_on_a_real_marked_positive_room H Q _ W.g W.O κ μ ν _ Z mp np (W.compact_foot.image proj) zc
  (tod6_canonical_foot_in_actual_signed_open W.K W.O W.d W.pos W.origin W.inside) zp W.signed
  (fun q h a b=>(A.raw q (W.domain h) a b).2.1) W.physical
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_entire_actual_canonical_family_of_a_mixed_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_entire_actual_canonical_family_of_an_ordinary_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric
