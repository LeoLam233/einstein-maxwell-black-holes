import C30RTod5TheSameClassicalStationaryPressureOnItsTruePhysicalBallPaysItsOwnCompactWeakIdentityR2
import TOD4_GRAPH_ACTUAL_INDEXED_TRUE_PRESSURE_COMMON_NATIVE_FIRST_JET
import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2
import TOD4_GRAPH_ACTUAL_OUTER_SLOPE_HOLDER_JET_COMPOSITION_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "V" => SpaceModel

/-- From the true classical divergence of every graph in a family,
obtain a common first Hölder modulus using its own pressure only.
The Lipschitz extension is for the interior analysis and agrees with
the given graph everywhere any term of the old equation is measured. -/
theorem c30rTod5_the_same_rescaled_classical_graphs_have_one_uniform_first_holder_jet_before_any_hessian_estimate
    {I:Type*}(F:I→Ix3→V×V→ℝ)(u:I→V→ℝ)
    (O:Set (V×V))(Oo:IsOpen O)(Ov:Convex ℝ O)
    (L:NNReal)(b ell:ℝ)(b0:0≤b)(ep:0<ell)
    (us:∀a,ContDiffOn ℝ 2 (u a) (ball 0 2))
    (ud:∀a x,x∈ball (0:V) 2→‖fderiv ℝ (u a) x‖≤(L:ℝ))
    (room:∀a x,x∈ball (0:V) 2→(x,actualGraphSpatialLiftSlope (u a) x)∈O)
    (fs:∀a i,ContDiffOn ℝ 2 (F a i) O)
    (price:∀a i z,z∈O→‖fderiv ℝ (F a i) z‖≤b)
    (ellip:∀a z,z∈O→∀v:V,ell*‖v‖^2≤∑i:Ix3,
      (∑j:Ix3,fderiv ℝ (F a i) z (0,endUnitAxis j)*v j)*v i)
    (law:∀a x,x∈ball (0:V) 2→∑i:Ix3,
      graphDir (endUnitAxis i) (fun y=>F a i (y,actualGraphSpatialLiftSlope (u a) y)) x=0):
    ∃ α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀a i,ActualGraphLocalScalarHolderBound
      (ball (0:V) (1/8:ℝ)) α C (graphDir (endUnitAxis i) (u a)):=by
  classical
  have lon(a:I):LipschitzOnWith L (u a) (ball 0 2):=by
    apply (convex_ball (0:V) 2).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
    · intro y h
      exact ((us a).contDiffAt (isOpen_ball.mem_nhds h)).differentiableAt (by norm_num)
    · exact ud a
  choose v vl eq using fun a=>(lon a).extend_real
  let U:Opens V:=⟨ball 0 2,isOpen_ball⟩
  let Pt:=actualGraphStationaryJetProject
  let K:Set ActualGraphFullJet:=Pt ⁻¹' O
  let U₁:=ball (0:V) (1:ℝ)
  let G:=fun (a:I)(i:Ix3)=>F a i∘Pt
  let Z:=fun (_:I) (_:ActualGraphFullJet)=>(0:ℝ)
  let b' := b*(1+‖Pt‖)
  have b'0:0≤b':=by positivity
  have Ko:IsOpen K:=Oo.preimage Pt.continuous
  have Kv:Convex ℝ K:=Ov.linear_preimage Pt.toLinearMap
  have eg(a:I)(y:V)(hy:y∈U):u a=ᶠ[𝓝 y]v a:=
    (U.isOpen.eventually_mem hy).mono (fun z h=>eq a h)
  have jet(a:I)(y:V)(hy:y∈U):
      actualGraphFullJetDisplay (u a) y=actualGraphFullJetDisplay (v a) y:=by
    unfold actualGraphFullJetDisplay
    rw [(eg a y hy).self_of_nhds,(eg a y hy).fderiv_eq]
  have take(a:I)(y:V)(hy:y∈U):actualGraphFullJetDisplay (v a) y∈K:=by
    rw [←jet a y hy]
    exact room a y hy
  have gs(a:I)(i:Ix3):ContDiffOn ℝ 2 (G a i) K:=
    (fs a i).comp Pt.contDiff.contDiffOn (fun _ z=>z)
  have d(a:I)(i:Ix3)(z:ActualGraphFullJet)(hz:z∈K):
      fderiv ℝ (G a i) z=(fderiv ℝ (F a i) (Pt z)).comp Pt:=by
    have one:=((fs a i).contDiffAt (Oo.mem_nhds hz)).differentiableAt (by norm_num)
    exact (one.hasFDerivAt.comp z Pt.hasFDerivAt).fderiv
  have gd(a:I)(i:Ix3)(z:ActualGraphFullJet)(hz:z∈K):‖fderiv ℝ (G a i) z‖≤b':=by
    rw [d a i z hz]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (price a i _ hz) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) b0))
  have ellipt(a:I)(z:ActualGraphFullJet)(hz:z∈K)(w:V):
      ell*‖w‖^2≤∑i:Ix3,(∑j:Ix3,fderiv ℝ (G a i) z (0,0,endUnitAxis j)*w j)*w i:=by
    simp only [d a _ z hz,ContinuousLinearMap.comp_apply]
    exact ellip a _ hz w
  have ch(a:I)(k:Ix3)(s:ℝ)(_sn:0 < |s|)(ss:|s| < (1/4:ℝ)):
      ∀ᵐ x ∂(volume:Measure V),x∈closedBall (0:V) (2*(1/4:ℝ))→
        ∀t∈Icc (0:ℝ) 1,actualGraphOriginalChord (v a) (endUnitAxis k) s x t∈K:=by
    apply Eventually.of_forall
    intro x hx t ht
    have xnorm:‖x‖≤2*(1/4:ℝ):=by simpa only [mem_closedBall,dist_zero_right] using hx
    have xU:x∈U:=by change x∈ball (0:V) 2;rw [mem_ball,dist_zero_right];linarith
    have ax:‖endUnitAxis k‖=1:=by rw [endUnitAxis_basis];exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one k
    have xg:x+s • endUnitAxis k∈U:=by
      change x+s • endUnitAxis k∈ball (0:V) 2
      rw [mem_ball,dist_zero_right]
      have h₀:=norm_add_le x (s • endUnitAxis k)
      rw [norm_smul,Real.norm_eq_abs,ax,mul_one] at h₀
      linarith only [h₀,xnorm,ss]
    exact Kv (take a x xU) (take a _ xg) (by linarith only [ht.2]) ht.1 (by ring)
  have cv(a:I):ContDiffOn ℝ 2 (v a) U:=(us a).congr (fun y hy=>(eq a hy).symm)
  have js(a:I):ContDiffOn ℝ 1 (actualGraphFullJetDisplay (v a)) U:=
    actualGraph_full_jet_local_regular U U.isOpen (v a) 1 (by
      have E:((1:WithTop ENat)+1)=2:=by norm_num
      simpa only [E] using cv a)
  have reg(a:I)(i:Ix3):ContDiffOn ℝ 1 (fun y=>G a i (actualGraphFullJetDisplay (v a) y)) U:=
    ((gs a i).of_le (by norm_num)).comp (js a) (take a)
  have iG(a:I)(i:Ix3):
      IntegrableOn (fun y=>G a i (actualGraphFullJetDisplay (v a) y)) (closedBall (0:V) 1) volume:=
    ((reg a i).continuousOn.mono (closedBall_subset_ball (by norm_num))).integrableOn_compact (isCompact_closedBall _ _)
  have div(a:I)(x:V)(hx:x∈U):
      ∑i:Ix3,chartDirectional (endUnitAxis i) (fun y=>G a i (actualGraphFullJetDisplay (v a) y)) x=0:=by
    have E(i:Ix3):(fun y=>G a i (actualGraphFullJetDisplay (v a) y))=ᶠ[𝓝 x]
        (fun y=>F a i (y,actualGraphSpatialLiftSlope (u a) y)):=
      (U.isOpen.eventually_mem hx).mono (fun y hy=>congrArg (G a i) (jet a y hy).symm)
    change ∑i:Ix3,fderiv ℝ (fun y=>G a i (actualGraphFullJetDisplay (v a) y)) x (endUnitAxis i)=0
    simp_rw [(E _).fderiv_eq]
    exact law a x hx
  have weak(a:I)(φ:V→ℝ)(c:ContDiff ℝ ∞ φ)(sub:tsupport φ⊆U₁):
      (∫x,stationaryGraphWeakIntegrand (fun y i=>G a i (actualGraphFullJetDisplay (v a) y))
        (fun y=>Z a (actualGraphFullJetDisplay (v a) y)) φ x)=0:=by
    have ss:tsupport φ⊆U:=sub.trans (ball_subset_ball (by norm_num))
    have cc:HasCompactSupport φ:=(isCompact_closedBall (0:V) 2).of_isClosed_subset
      (isClosed_tsupport φ) (ss.trans ball_subset_closedBall)
    exact c30rTod5_the_actual_classical_stationary_flux_zero_pays_its_own_original_compact_tests U
      (fun y i=>G a i (actualGraphFullJetDisplay (v a) y)) (reg a) (div a) φ ⟨c,cc,ss⟩
  have zeroD(a:I)(z:ActualGraphFullJet):fderiv ℝ (Z a) z=0:=
    (hasFDerivAt_const (0:ℝ) z).fderiv
  have zeroC(a:I):ContinuousOn (fderiv ℝ (Z a)) K:=by
    rw [show fderiv ℝ (Z a)=(fun _=>0) from funext (zeroD a)]
    exact continuousOn_const
  obtain ⟨α,C,ap,a1,C0,H⟩:=
    actualGraph_indexed_true_pressure_produces_common_native_first_holder_jet G Z v L vl 0
      (1/4) 1 ell b' (by norm_num) (by norm_num) (by norm_num) ep b'0 (fun _=>K)
      (fun a i q hq=>((gs a i).contDiffAt (Ko.mem_nhds hq)).differentiableAt (by norm_num))
      (fun a i=>((gs a i).fderiv_of_isOpen Ko (m:=1) (by norm_num)).continuousOn)
      (fun _ q _=>differentiableAt_const _) zeroC
      gd (fun a q _=>by simpa only [zeroD a q,norm_zero] using b'0)
      ellipt ch iG (fun _=>integrableOn_zero) weak
  refine ⟨α,C,ap,a1,C0,fun a i=>?_⟩
  have inc:ball (0:V) (1/8:ℝ)⊆U:=ball_subset_ball (by norm_num)
  have read(y:V)(hy:y∈ball (0:V) (1/8:ℝ)):
      graphDir (endUnitAxis i) (u a) y=graphDir (endUnitAxis i) (v a) y:=
    congrArg (fun X:V→L[ℝ]ℝ=>X (endUnitAxis i)) (eg a y (inc hy)).fderiv_eq
  have HH:ActualGraphLocalScalarHolderBound (ball (0:V) (1/8:ℝ)) α C (graphDir (endUnitAxis i) (v a)):=by
    have eqr:(1/4:ℝ)/2=1/8:=by norm_num
    rw [←eqr]
    exact H a i
  exact ⟨fun y hy=>by rw [read y hy];exact HH.1 y hy,
    fun y hy z hz=>by rw [read y hy,read z hz];exact HH.2 y hy z hz⟩

#print axioms c30rTod5_the_same_rescaled_classical_graphs_have_one_uniform_first_holder_jet_before_any_hessian_estimate
end
end EMClassification.Tod4

