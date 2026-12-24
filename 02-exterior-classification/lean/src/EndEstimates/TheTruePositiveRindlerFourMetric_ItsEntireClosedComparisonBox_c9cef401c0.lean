import C30RTod6EveryFiniteJetOfTheSameTrueOriginalPhysicalRindlerBlowupIsUniformOnItsWholeCompactAngularAndSpacetimeWindow
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.Recovery
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Once a true four-dimensional pull has nonzero determinant, reading its
original Lorentz metric on four physical columns actually produces a full
Lorentz frame. No new frame hypothesis is imposed on the PDE test. -/
private theorem tod6_open_zoom_from_physical_four_columns
 (H:ClassificationInput (M:=M) (S:=S))(x:M)(G:Cov2)(z:E)(J:E→L[ℝ]TVec x)
 (det:IsUnit (G z).det)(read:∀i j:Ix4,G z i j=H.g x (J (eAxis i)) (J (eAxis j))):
 (G z).transpose=G z ∧ ∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v):=by
 have full(u v:E):chartB G z u v=H.g x (J u) (J v):=by
  rw [chartB_eval]
  simp_rw [read]
  conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring
 have sy:(G z).transpose=G z:=by
  ext i j
  exact (read j i).trans ((H.norm_original_g_is_symmetric_at_physical_tangents x (J (eAxis j)) (J (eAxis i))).trans (read i j).symm)
 obtain ⟨A,ar⟩:=H.lorentz x
 let T:E→L[ℝ]E:=A.toContinuousLinearMap.comp J
 have qr(u v:E):chartB G z u v=graphMinkowskiPair (T u) (T v):=(full u v).trans (ar (J u) (J v))
 have inj:Injective T:=by
  intro u v h
  apply horizon_chartB_injective_of_det G z det
  ext w;rw [qr,qr,h]
 let F:E≃L[ℝ]E:=(LinearEquiv.ofBijective T.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
 exact ⟨sy,F,qr⟩

private theorem tod6_true_regular_zoom_lorentz (H:ClassificationInput (M:=M) (S:=S))
 (X:E→M)(g:Cov2)(O:Opens E)(μ ν κ e:ℝ)(a:Ω)(z:E)(mp:0<μ)(np:0<ν)(ep:0<e)
 (phys:∀q∈O,0<q 0→0<q 1→X q∈H.outside ∧ g q=restMassActualNativeSpacetimeTensorPull X H.g q):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun q:E=>c30rTod5LiftArmScreen a+e • ψ q
 let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ e a
 f z∈O→0<axisRead 1 z→IsUnit (G z).det→
 (G z).transpose=G z ∧ ∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v):=by
 intro ψ f G fo rad det
 let D:=fderiv ℝ ψ z
 let E₄:=mfderiv NativeSpaceTimeModel STModel X (f z)
 let P:=normalizedRindlerShapeJacobian ψ z
 let J:E→L[ℝ]TVec (X (f z)):=E₄.comp D
 have actual:= (tod6_zoom_true_positive_germ H X g O μ ν κ e a z mp np ep rad phys fo).2.self_of_nhds
 have h₀:0<f z 0:=by
  change 0<(c30rTod5LiftArmScreen a+e • actualTwoRatioRindlerShape μ ν κ z) 0
  simpa [c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using (mul_pos ep (mul_pos (mul_pos mp rad) (Real.exp_pos (κ*axisRead 0 z))))
 have h₁:0<f z 1:=by
  change 0<(c30rTod5LiftArmScreen a+e • actualTwoRatioRindlerShape μ ν κ z) 1
  simpa [c30rTod5LiftArmScreen,actualTwoRatioRindlerShape,eAxis] using (mul_pos ep (mul_pos (mul_pos np rad) (Real.exp_pos (-(κ*axisRead 0 z)))))
 have actualG:g (f z)=restMassActualNativeSpacetimeTensorPull X H.g (f z):=(phys _ fo h₀ h₁).2
 apply tod6_open_zoom_from_physical_four_columns H (X (f z)) G z J det
 intro i j
 calc
  G z i j=(P.transpose*g (f z)*P) i j:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) actual
  _=chartB g (f z) (D (eAxis i)) (D (eAxis j)):=by
    exact norm_frame_pull_reads_actual_cov g (f z) (fun k=>D (eAxis k)) i j
  _=chartB (restMassActualNativeSpacetimeTensorPull X H.g) (f z) (D (eAxis i)) (D (eAxis j)):=by
    rw [chartB_eval,chartB_eval,actualG]
  _=H.g (X (f z)) (J (eAxis i)) (J (eAxis j)):=
    actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings H.g X (f z) (D (eAxis i)) (D (eAxis j))

private theorem tod6_fixed_smooth_positive_zoom_fibre
 {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (f:V×E→ℝ)(O:Set (V×E))(W:Set E)(v:V)
 (sm:ContDiffOn ℝ ∞ f O)(inc:MapsTo (fun z:E=>(v,z)) W O):
 ContDiffOn ℝ ∞ (fun z=>f (v,z)) W:=by
 have ins:ContDiff ℝ ∞ (fun z:E=>(v,z)):=contDiff_const.prodMk contDiff_id
 exact sm.comp ins.contDiffOn inc

private theorem tod6_clock_square_continuous_in_the_real_open_chart
 (G:Cov2)(φ:E→ℝ)(W:Set E)(wo:IsOpen W)(gs:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
 (ds:∀z∈W,(G z).det≠0)(φs:ContDiffOn ℝ ∞ φ W):ContinuousOn (graphActualClockSquare G φ) W:=by
 intro x hx
 have nh:=wo.mem_nhds hx
 have f(i:Ix4):ContDiffAt ℝ 2 (fun z=>graphActualClockCovector φ z i) x:=
  actualGraph_clock_covector_smooth_two φ x ((φs.contDiffAt nh).of_le (by simp)) i
 have c(i j:Ix4):ContDiffAt ℝ 2 (fun z=>(G z)⁻¹ i j) x:=
  ((actualMatrix_inverse_coefficient_contDiffOn W G gs ds i j).contDiffAt nh).of_le (by simp)
 have l(i:Ix4):ContDiffAt ℝ 2 (fun z=>graphActualClockGradient G φ z i) x:=by
  change ContDiffAt ℝ 2 (fun z=>∑j:Ix4,(G z)⁻¹ i j*graphActualClockCovector φ z j) x
  exact ContDiffAt.sum (fun j _=>(c i j).mul (f j))
 have q:ContDiffAt ℝ 2 (graphActualClockSquare G φ) x:=by
  unfold graphActualClockSquare
  exact (ContDiffAt.sum (fun i _=>(f i).mul (l i))).neg
 exact q.continuousAt.continuousWithinAt

/-- The box furnished by the actual weighted estimate lies in one honest open
domain on which its original normalized metric is smooth, invertible, symmetric
and Lorentz, its actual events lie in the original DOC, and its own wall clock
is temporal. The hypotheses on the closed box are precisely the scalar and
determinant already supplied by the same metric's cost, not open extensions. -/
theorem c30rTod6_the_genuine_normal_and_angular_zoom_of_the_original_positive_gravity_physical_metric_has_its_own_open_lorentz_and_temporal_domain_around_the_entire_closed_test_box
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(g:Cov2)(O:Opens E)(μ ν κ e:ℝ)(a:Ω)
 (mp:0<μ)(np:0<ν)(ep:0<e)(gs:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (phys:∀q∈O,0<q 0→0<q 1→X q∈H.outside ∧ g q=restMassActualNativeSpacetimeTensorPull X H.g q)
 (Z:Set E)(φ:E→ℝ)(fs:ContDiffOn ℝ ∞ φ {z:E|0<axisRead 1 z}):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let f:=fun q:E=>c30rTod5LiftArmScreen a+e • ψ q
 let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ e a
 (∀z∈Z,f z∈O ∧ 0<axisRead 1 z ∧ IsUnit (G z).det ∧ 0<graphActualClockSquare G φ z)→
 ∃W:Opens E,Z⊆W ∧ (∀z∈W,f z∈O ∧ X (f z)∈H.outside ∧ 0<axisRead 1 z) ∧
 (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧ ∀z∈W,IsUnit (G z).det ∧ (G z).transpose=G z ∧
 (∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v)) ∧ 0<graphActualClockSquare G φ z:=by
 intro ψ f G box
 let rad:Set E:={z|0<axisRead 1 z}
 have ro:IsOpen rad:=isOpen_Ioi.preimage (axisRead 1).continuous
 let W₀:Set E:=f ⁻¹' (O:Set E) ∩ rad
 have js:=tod6_zoom_regular_joint_jet g O μ ν κ gs
 let insert:E→((ℝ×Ω)×E):=fun z=>((e,a),z)
 have ci:ContDiff ℝ ∞ insert:=contDiff_const.prodMk contDiff_id
 let loc:((ℝ×Ω)×E)→E:=fun u=>c30rTod5LiftArmScreen u.1.2+u.1.1 • actualTwoRatioRindlerShape μ ν κ u.2
 let V:Set ((ℝ×Ω)×E):=loc ⁻¹' (O:Set E)
 have map:MapsTo insert W₀ V:=by intro z hz;exact hz.1
 have rjet(i j:Ix4):ContDiffOn ℝ ∞ (fun u:((ℝ×Ω)×E)=>c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ u.1 u.2 i j) V:=js.2 i j
 have w₀:IsOpen W₀:=(O.isOpen.preimage (js.1.comp ci.continuous)).inter ro
 have eq(z:E)(hz:z∈W₀):X (f z)∈H.outside ∧ G=ᶠ[𝓝 z]c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (e,a):=
  tod6_zoom_true_positive_germ H X g O μ ν κ e a z mp np ep hz.2 phys hz.1
 have sm(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) W₀:=by
  have signed:ContDiffOn ℝ ∞ (fun z=>c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (e,a) z i j) W₀:=
   tod6_fixed_smooth_positive_zoom_fibre (fun u:((ℝ×Ω)×E)=>c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ u.1 u.2 i j) V W₀ (e,a) (rjet i j) map
  exact signed.congr (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i j) (eq z hz).2.self_of_nhds)
 let W₁:Set E:={z|z∈W₀ ∧ (G z).det≠0}
 have w₁:IsOpen W₁:=by
  apply isOpen_iff_mem_nhds.2
  intro z hz
  have hd:ContinuousAt (fun q=>(G q).det) z:=(actualMatrix_det_contDiffOn W₀ G sm).continuousOn.continuousAt (w₀.mem_nhds hz.1)
  have ne:∀ᶠ q in 𝓝 z,(G q).det≠0:=hd (isOpen_compl_singleton.mem_nhds (show (G z).det∈({0}ᶜ:Set ℝ) from hz.2))
  exact Filter.Eventually.and (show ∀ᶠ q in 𝓝 z,q∈W₀ from w₀.mem_nhds hz.1) ne
 have sub:W₁⊆W₀:=fun _ hz=>hz.1
 have clock:=tod6_clock_square_continuous_in_the_real_open_chart G φ W₁ w₁ (fun i j=>(sm i j).mono sub)
   (fun _ hz=>hz.2) (fs.mono (fun _ hz=>hz.1.2))
 let W:Set E:={z|z∈W₁ ∧ 0<graphActualClockSquare G φ z}
 have wo:IsOpen W:=by
  apply isOpen_iff_mem_nhds.2
  intro z hz
  have co:ContinuousAt (graphActualClockSquare G φ) z:=clock.continuousAt (w₁.mem_nhds hz.1)
  have pos:∀ᶠ q in 𝓝 z,0<graphActualClockSquare G φ q:=co (isOpen_Ioi.mem_nhds hz.2)
  exact Filter.Eventually.and (show ∀ᶠ q in 𝓝 z,q∈W₁ from w₁.mem_nhds hz.1) pos
 refine ⟨⟨W,wo⟩,?_,?_,?_,?_⟩
 · intro z hz;obtain ⟨fo,r,dt,c⟩:=box z hz;exact ⟨⟨⟨fo,r⟩,dt.ne_zero⟩,c⟩
 · intro z hz;exact ⟨hz.1.1.1,(eq z hz.1.1).1,hz.1.1.2⟩
 · intro i j;exact (sm i j).mono (fun _ hz=>hz.1.1)
 · intro z hz
   have dt:IsUnit (G z).det:=isUnit_iff_ne_zero.mpr hz.1.2
   have h:=tod6_true_regular_zoom_lorentz H X g O μ ν κ e a z mp np ep phys hz.1.1.1 hz.1.1.2 dt
   exact ⟨dt,h.1,h.2,hz.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_genuine_normal_and_angular_zoom_of_the_original_positive_gravity_physical_metric_has_its_own_open_lorentz_and_temporal_domain_around_the_entire_closed_test_box
