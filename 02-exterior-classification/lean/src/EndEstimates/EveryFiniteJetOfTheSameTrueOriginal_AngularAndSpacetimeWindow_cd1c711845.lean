import C30RTod5TheSameSignedPositiveRindlerWriterItselfPaysTheTrueRectangularWeightedAngleReserveOnItsLiteralPhysicalNormalAndAngularBlowupR2
import C30RTod6OrdinaryGaussianFourRealFluxRows

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Y" => ((ℝ×Ω)×E)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- The same coordinate legs and nesting as graphMetricD and graphMetricDD. -/
def c30rTod6OriginalZoomCoordinateWord (f:E→ℝ):(n:ℕ)→(Fin n→Ix4)→E→ℝ
 | 0,_,z=>f z
 | n+1,I,z=>normActualOrdinaryPartial (c30rTod6OriginalZoomCoordinateWord f n (fun i=>I i.succ)) (eAxis (I 0)) z

private theorem tod6_zoom_one_true_fibre_derivative
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (f:V×E→ℝ)(O:Set (V×E))(op:IsOpen O)(sm:ContDiffOn ℝ ∞ f O)(v:E):
 ContDiffOn ℝ ∞ (fun z:V×E=>normActualOrdinaryPartial (fun w=>f (z.1,w)) v z.2) O:=by
 have d:=sm.fderiv_of_isOpen op (m:=∞) (by simp)
 refine (d.clm_apply (contDiffOn_const (c:=((0,v):V×E)))).congr ?_
 intro z hz
 let j:E→V×E:=fun w=>(z.1,w)
 have J:HasFDerivAt j (ContinuousLinearMap.inr ℝ V E) z.2:=
   (hasFDerivAt_const (c:=z.1) z.2).prodMk (hasFDerivAt_id z.2)
 have D:=((sm.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
 change fderiv ℝ (f∘j) z.2 v=(fderiv ℝ f z) (0,v)
 exact congrArg (fun A:E→L[ℝ]ℝ=>A v) (D.comp z.2 J).fderiv

private theorem tod6_zoom_all_true_fibre_derivatives
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (f:V×E→ℝ)(O:Set (V×E))(op:IsOpen O)(sm:ContDiffOn ℝ ∞ f O)(n:ℕ)(I:Fin n→Ix4):
 ContDiffOn ℝ ∞ (fun z:V×E=>c30rTod6OriginalZoomCoordinateWord (fun w=>f (z.1,w)) n I z.2) O:=by
 induction n with
 | zero=>exact sm
 | succ n ih=>
   exact tod6_zoom_one_true_fibre_derivative _ O op (ih (fun i=>I i.succ)) (eAxis (I 0))

private theorem tod6_zoom_coordinate_word_is_local
 {f g:E→ℝ}(n:ℕ)(I:Fin n→Ix4)(z:E)(eq:f=ᶠ[𝓝 z]g):
 c30rTod6OriginalZoomCoordinateWord f n I z=c30rTod6OriginalZoomCoordinateWord g n I z:=by
 induction n generalizing z with
 | zero=>exact eq.self_of_nhds
 | succ n ih=>
   have h:c30rTod6OriginalZoomCoordinateWord f n (fun i=>I i.succ)=ᶠ[𝓝 z]
     c30rTod6OriginalZoomCoordinateWord g n (fun i=>I i.succ):=
     eq.eventually_nhds.mono (fun z q=>ih (fun i=>I i.succ) z q)
   exact congrArg (fun A:E→L[ℝ]ℝ=>A (eAxis (I 0))) h.fderiv_eq

private theorem tod6_zoom_coordinate_bank_on_compact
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

def c30rTod6OriginalPhysicalPositiveZoom
 (X:E→M)(h:MetricField M)(μ ν κ ε:ℝ)(a:Ω)(z:E):Matrix Ix4 Ix4 ℝ:=
 let f:=fun w:E=>c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ ν κ w
 let J:=normalizedRindlerShapeJacobian f z
 (ε⁻¹^2) • (J.transpose * restMassActualNativeSpacetimeTensorPull X h (f z) * J)

private theorem tod6_zoom_location (μ ν κ ε:ℝ)(a:Ω)(z:E)(mp:0<μ)(np:0<ν)(ep:0<ε)(zp:0<axisRead 1 z):
 let f:=c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ ν κ z
 0<f 0 ∧ 0<f 1:=by
 intro f
 have a0:0<ε*(μ*axisRead 1 z*Real.exp (κ*axisRead 0 z)):=mul_pos ep (mul_pos (mul_pos mp zp) (Real.exp_pos _))
 have a1:0<ε*(ν*axisRead 1 z*Real.exp (-(κ*axisRead 0 z))):=mul_pos ep (mul_pos (mul_pos np zp) (Real.exp_pos _))
 constructor
 · simpa [f,c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using a0
 · simpa [f,c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using a1

theorem tod6_zoom_regular_joint_jet (g:Cov2)(O:Opens E)(μ ν κ:ℝ)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O):
 let G:=c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ
 let Ψ:=fun (e:ℝ)(a:Ω)(z:E)=>c30rTod5LiftArmScreen a+e • actualTwoRatioRindlerShape μ ν κ z
 let loc:Y→E:=fun u=>Ψ u.1.1 u.1.2 u.2
 Continuous loc ∧ ∀i j,ContDiffOn ℝ ∞ (fun u:Y=>G u.1 u.2 i j) (loc ⁻¹' (O:Set E)):=by
 classical
 intro G Ψ loc
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have as:ContDiff ℝ ∞ c30rTod5LiftArmScreen:=by
  change ContDiff ℝ ∞ (fun a:Ω=>a.1 • eAxis 2+a.2 • eAxis 3)
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
 have ls:ContDiff ℝ ∞ loc:=(as.comp (contDiff_snd.comp contDiff_fst)).add
   ((contDiff_fst.comp contDiff_fst).smul (ps.comp contDiff_snd))
 let V:=loc ⁻¹' (O:Set E)
 refine ⟨ls.continuous,?_⟩
 intro i j
 have raw(k l:Ix4):ContDiffOn ℝ ∞ (fun q:Y=>g (loc q) k l) V:=
  (sm k l).comp ls.contDiffOn (fun _ hq=>hq)
 have jac(k l:Ix4):ContDiff ℝ ∞ (fun q:Y=>normalizedRindlerShapeJacobian ψ q.2 k l):=by
  have j₀:ContDiff ℝ ∞ (fun w:E=>fderiv ℝ ψ w (eAxis l)):=
   (ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  exact (axisRead k).contDiff.comp (j₀.comp contDiff_snd)
 change ContDiffOn ℝ ∞ (fun q:Y=>∑k:Ix4,(∑l:Ix4,normalizedRindlerShapeJacobian ψ q.2 l i*g (loc q) l k)*normalizedRindlerShapeJacobian ψ q.2 k j) V
 exact ContDiffOn.sum (fun k _=>(ContDiffOn.sum (fun l _=>(jac l i).contDiffOn.mul (raw l k))).mul (jac k j).contDiffOn)

private theorem tod6_zoom_compact_coordinate_bank (g:Cov2)(O:Opens E)(μ ν κ:ℝ)
 (K:Set Ω)(Z:Set E)(kc:IsCompact K)(zc:IsCompact Z)(foot:∀a∈K,c30rTod5LiftArmScreen a∈O)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O):
 let G:=c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ
 let Ψ:=fun (e:ℝ)(a:Ω)(z:E)=>c30rTod5LiftArmScreen a+e • actualTwoRatioRindlerShape μ ν κ z
 ∃d>0,∀n:ℕ,∃B≥0,∀e∈Ioc (0:ℝ) d,∀a∈K,∀z∈Z, Ψ e a z∈O ∧
  ∀m:Fin (n+1),∀I:Fin m.val→Ix4,∀i j:Ix4,|c30rTod6OriginalZoomCoordinateWord (fun q=>G (e,a) q i j) m.val I z|≤B:=by
 classical
 intro G Ψ
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let loc:Y→E:=fun u=>Ψ u.1.1 u.1.2 u.2
 let V:=loc ⁻¹' (O:Set E)
 obtain ⟨ls,gs⟩:=tod6_zoom_regular_joint_jet g O μ ν κ sm
 have vo:IsOpen V:=O.isOpen.preimage ls
 let F:ℝ×(Ω×E)→Y:=fun q=>((q.1,q.2.1),q.2.2)
 have cf:Continuous F:=(continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
 have all:({0}:Set ℝ)×ˢ(K×ˢZ)⊆F ⁻¹' V:=by
  rintro ⟨t,a,z⟩ ⟨h,hK,hZ⟩
  have he:t=0:=h
  subst t
  change c30rTod5LiftArmScreen a+(0:ℝ) • ψ z∈O
  simpa only [zero_smul,add_zero] using foot a hK
 obtain ⟨I,W,io,wo,ic,wc,inc⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (kc.prod zc) (vo.preimage cf) all
 have zI:(0:ℝ)∈I:=ic (Set.mem_singleton 0)
 obtain ⟨r,rp,rI⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds zI)
 let d:=r/2
 have dp:0<d:=half_pos rp
 let V₀:=(Icc (0:ℝ) d ×ˢ K) ×ˢ Z
 have vc:IsCompact V₀:=(isCompact_Icc.prod kc).prod zc
 have sub:V₀⊆V:=by
  rintro ⟨⟨e,a⟩,z⟩ ⟨⟨he,ha⟩,hz⟩
  have hi:e∈I:=rI (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg he.1];exact he.2.trans_lt (half_lt_self rp))
  exact inc (show (e,(a,z))∈I×ˢW from ⟨hi,wc ⟨ha,hz⟩⟩)
 refine ⟨d,dp,?_⟩
 intro n
 let Id:= (Σm:Fin (n+1), Fin m.val→Ix4)×Ix4×Ix4
 let bank:=fun (b:Id)(q:Y)=>c30rTod6OriginalZoomCoordinateWord (fun z=>G q.1 z b.2.1 b.2.2) b.1.1.val b.1.2 q.2
 have cs(b:Id):ContinuousOn (bank b) V₀:=
  ((tod6_zoom_all_true_fibre_derivatives _ V vo (gs b.2.1 b.2.2) b.1.1.val b.1.2).continuousOn).mono sub
 obtain ⟨B,bp,bb⟩:=tod6_zoom_coordinate_bank_on_compact V₀ vc bank cs
 refine ⟨B,bp,?_⟩
 intro e he a ha z hz
 have mem:((e,a),z)∈V₀:=⟨⟨⟨he.1.le,he.2⟩,ha⟩,hz⟩
 refine ⟨sub mem,?_⟩
 intro m I i j
 exact bb (⟨⟨m,I⟩,i,j⟩:Id) ((e,a),z) mem

theorem tod6_zoom_true_positive_germ (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(g:Cov2)(O:Opens E)
 (μ ν κ e:ℝ)(a:Ω)(z:E)(mp:0<μ)(np:0<ν)(ep:0<e)(pos:0<axisRead 1 z)
 (phys:∀q∈O,0<q 0→0<q 1→X q∈H.outside ∧ g q=restMassActualNativeSpacetimeTensorPull X H.g q):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun q:E=>c30rTod5LiftArmScreen a+e • ψ q
 f z∈O→X (f z)∈H.outside ∧ c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ e a=ᶠ[𝓝 z]c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (e,a):=by
 intro ψ f ins
 have ps:ContDiff ℝ ∞ ψ:=(both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1
 have fm:Continuous f:=(continuous_const (y:=c30rTod5LiftArmScreen a)).add (ps.continuous.const_smul e)
 have po:=tod6_zoom_location μ ν κ e a z mp np ep pos
 refine ⟨(phys (f z) ins po.1 po.2).1,?_⟩
 have qm:∀ᶠ q:E in 𝓝 z,f q∈O:=(O.isOpen.preimage fm).mem_nhds ins
 have rm:∀ᶠ q:E in 𝓝 z,0<axisRead 1 q:=(isOpen_Ioi.preimage (axisRead 1).continuous).mem_nhds pos
 filter_upwards [qm,rm] with q hq hp
 obtain ⟨pa,pb⟩:=tod6_zoom_location μ ν κ e a q mp np ep hp
 let J:=normalizedRindlerShapeJacobian f q
 let pull:=fun m:Matrix Ix4 Ix4 ℝ=>(e⁻¹^2) • (J.transpose*m*J)
 have hh:restMassActualNativeSpacetimeTensorPull X H.g (f q)=g (f q):=(phys (f q) hq pa pb).2.symm
 change pull (restMassActualNativeSpacetimeTensorPull X H.g (f q))=_
 apply (congrArg pull hh).trans
 exact the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius g ψ (c30rTod5LiftArmScreen a) q e ep.ne' (ps.contDiffAt.differentiableAt (by simp))

/-- Uniform single scale for the true original spacetime pull, with a bound through any
specified finite order. The differential word is computed on the original positive
events, not on a surrogate comparison tensor. At the scale zero only the written
extension is evaluated. Centers and normalized time, radial and angular variables
can all vary independently inside the two compact sets. -/
theorem c30rTod6_the_actual_original_physical_rindler_metric_on_fixed_compact_spacetime_windows_and_all_admitted_angular_feet_owns_its_own_second_third_and_every_finite_coordinate_jet
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(g:Cov2)(O:Opens E)(μ ν κ:ℝ)(mp:0<μ)(np:0<ν)
 (K:Set Ω)(Z:Set E)(kc:IsCompact K)(zc:IsCompact Z)
 (foot:∀a∈K,c30rTod5LiftArmScreen a∈O)(pos:∀z∈Z,0<axisRead 1 z)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (phys:∀z∈O,0<z 0→0<z 1→X z∈H.outside ∧ g z=restMassActualNativeSpacetimeTensorPull X H.g z):
 let G:=c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ
 let Ψ:=fun (e:ℝ)(a:Ω)(z:E)=>c30rTod5LiftArmScreen a+e • actualTwoRatioRindlerShape μ ν κ z
 ∃d>0,∀n:ℕ,∃B≥0,∀e∈Ioc (0:ℝ) d,∀a∈K,∀z∈Z, Ψ e a z∈O ∧ X (Ψ e a z)∈H.outside ∧
  c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ e a=ᶠ[𝓝 z] G (e,a) ∧
  ∀m:Fin (n+1),∀I:Fin m.val→Ix4,∀i j:Ix4,
   |c30rTod6OriginalZoomCoordinateWord (fun q=>c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ e a q i j) m.val I z|≤B:=by
 classical
 intro G Ψ
 obtain ⟨d,dp,bank⟩:=tod6_zoom_compact_coordinate_bank g O μ ν κ K Z kc zc foot sm
 refine ⟨d,dp,?_⟩
 intro n
 obtain ⟨B,bp,all⟩:=bank n
 refine ⟨B,bp,?_⟩
 intro e he a ha z hz
 obtain ⟨ins,prices⟩:=all e he a ha z hz
 obtain ⟨out,eq⟩:=tod6_zoom_true_positive_germ H X g O μ ν κ e a z mp np he.1 (pos z hz) phys ins
 refine ⟨ins,out,eq,?_⟩
 intro m I i j
 have vals:(fun q=>c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ e a q i j)=ᶠ[𝓝 z](fun q=>G (e,a) q i j):=
  eq.mono (fun q h=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) h)
 calc
  _ = |c30rTod6OriginalZoomCoordinateWord (fun q=>G (e,a) q i j) m.val I z|:=congrArg (fun t:ℝ=>|t|) (tod6_zoom_coordinate_word_is_local m.val I z vals)
  _ ≤ B:=prices m I i j
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_original_physical_rindler_metric_on_fixed_compact_spacetime_windows_and_all_admitted_angular_feet_owns_its_own_second_third_and_every_finite_coordinate_jet
