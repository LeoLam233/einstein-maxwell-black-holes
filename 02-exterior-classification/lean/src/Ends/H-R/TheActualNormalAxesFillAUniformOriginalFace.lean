import TOD6_OTHER_END_ACTUAL_C30R_A_NATIVE_FIXED_ANGLE_HORIZON_LINE_WITH_ITS_OWN_PHYSICAL_NONAFFINITY_HAS_ONE_CENTERED_AFFINE_CLOCK_AND_AN_EXACT_TWO_SIDED_INVERSE_ON_THE_ENTIRE_ORIGINAL_SUBINTERVAL_R2
import TOD6_OTHER_END_ACTUAL_C30R_GENUINE_ONE_SIDED_AFFINE_GEODESIC_FROM_THE_SELECTED_CORNER_LIP_IS_READ_ON_ITS_ENTIRE_OUTGOING_PARAMETER_INTERVAL_BY_THE_ORIGINAL_MAXIMAL_AFFINE_PHASE_USING_THE_TRUE_NEGATIVE_INITIAL_VALUE_PATCH_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_CORNER_FOOT_CLOCK_HAS_A_TRUE_POSITIVE_AFFINE_REPARAMETRIZATION_WITH_BOTH_NATIVE_JETS_ON_THE_CLOSED_OUTGOING_HALF_WITHOUT_ANY_PREGEODESIC_EQUATION_ON_THE_ARTIFICIAL_NEGATIVE_SIDE_R2
import Mathlib.Analysis.Calculus.Deriv.Prod
import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SEPARATED_CORNER_FOOT_FLOW_HAS_ONE_SMOOTH_NONAFFINITY_ON_A_FULL_ROOM_AND_SATISFIES_ITS_ORIGINAL_PHYSICAL_PREGEODESIC_EQUATION_ON_THE_WHOLE_CLOSED_OUTGOING_HALF_INCLUDING_THE_COMMON_LIP_R4
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_NATIVE_BIFURCATION_RAY_WITH_ITS_OWN_CLOSED_HALF_NONAFFINITY_HAS_THE_ENTIRE_PHYSICAL_CLOCK_IN_ONE_MAXIMAL_AFFINE_GENERATOR_AND_A_POSITIVE_PHYSICAL_VELOCITY_FACTOR_R2
import TOD6_OTHER_END_ACTUAL_C30R_ON_EVERY_ATTAINED_SIGNED_AFFINE_PARAMETER_THE_ORIGINAL_MAXIMAL_GEODESIC_IS_THE_CANONICAL_TRUE_SPACETIME_EXPONENTIAL_OF_THE_SCALED_INITIAL_VECTOR_EVEN_ON_THE_NEGATIVE_SIDE_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
theorem c30r_native_jets_of_the_explicit_integrated_outgoing_corner_clock
    (G : Cov2) (κ : ℝ → ℝ) (x v : ℝ → SpaceTimeModel)
    (ε : ℝ) (hε : 0 < ε)
    (hκ : ContinuousOn κ (Icc (-ε) ε))
    (hx : ∀ s ∈ Ioo (-ε) ε, HasDerivAt x (v s) s)
    (hv : ∀ s ∈ Ioo (-ε) ε, 0 ≤ s → HasDerivAt v
      (κ s • v s -
        chartGamma G (x s) (v s) (v s)) s) :
    ∃ (Φ : ℝ → ℝ) (l r : ℝ), Φ=horizonGeneratorAffineClock (fun t=>κ (max (-ε) (min ε t))) ∧ Φ 0 = 0 ∧ StrictMono Φ ∧ l=Φ (-ε) ∧ r=Φ ε ∧ l < 0 ∧ 0 < r ∧
      ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ Continuous ψ ∧ (∀u∈Icc (-ε) ε, ψ (Φ u)=u) ∧
      ∃ U : ℝ → SpaceTimeModel, U 0 = v 0 ∧ (∀u∈Icc (-ε) ε,∃c:ℝ,0<c ∧ U (Φ u)=c • v u) ∧
        ∀ t ∈ Ioo l r, 0 ≤ t → 0 ≤ ψ t ∧ ψ t ∈ Ioo (-ε) ε ∧
          HasDerivAt (x ∘ ψ) (U t) t ∧
          HasDerivAt U (-chartGamma G (x (ψ t)) (U t) (U t)) t := by
  let f := fun s : ℝ => max (-ε) (min ε s)
  have hF : Continuous f := continuous_const.max (continuous_const.min continuous_id)
  have hFit (s : ℝ) : f s ∈ Icc (-ε) ε := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hEq (s : ℝ) (hs : s ∈ Icc (-ε) ε) : f s = s := by
    simp only [f,min_eq_right hs.2,max_eq_right hs.1]
  let κ' := κ ∘ f
  have hC : Continuous κ' := continuousOn_univ.mp (hκ.comp hF.continuousOn (fun s _ => hFit s))
  let Φ := horizonGeneratorAffineClock κ'
  let a := horizonGeneratorAffineFactor κ'
  have hZ : Φ 0 = 0 := by simp [Φ,horizonGeneratorAffineClock]
  have hMono : StrictMono Φ := horizon_generator_affine_clock_strict_mono κ' hC
  let l := Φ (-ε)
  let r := Φ ε
  have hl : l < 0 := hZ ▸ hMono (neg_lt_zero.mpr hε)
  have hr : 0 < r := hZ ▸ hMono hε
  obtain ⟨ψ,hψ,hClosed,hD⟩ := horizon_actual_affine_clock_has_local_original_inverse κ' hC
    (show -ε < ε by linarith)
  have hψ0 : ψ 0 = 0 := hMono.injective (((hClosed 0 ⟨hl.le,hr.le⟩).2).trans hZ.symm)
  let U := fun s => (a (ψ s))⁻¹ • v (ψ s)
  have right (u : ℝ) (hu : u ∈ Icc (-ε) ε) : ψ (Φ u) = u := by
    apply hMono.injective
    exact (hClosed (Φ u) ⟨hMono.monotone hu.1,hMono.monotone hu.2⟩).2
  refine ⟨Φ,l,r,rfl,hZ,hMono,rfl,rfl,hl,hr,ψ,hψ0,hψ,right,U,by simp [U,hψ0,a,horizonGeneratorAffineFactor],?_,?_⟩
  · intro u hu
    refine ⟨(a u)⁻¹,inv_pos.mpr (horizon_generator_affine_factor_positive κ' u),?_⟩
    change (a (ψ (Φ u)))⁻¹ • v (ψ (Φ u))=(a u)⁻¹ • v u
    rw [right u hu]
  intro t ht nonneg
  have pt : 0 ≤ ψ t := by
    by_contra h
    have step := hMono (lt_of_not_ge h)
    have original:Φ (ψ t)=t:=(hClosed t (Ioo_subset_Icc_self ht)).2
    rw [original,hZ] at step
    exact (not_lt_of_ge nonneg) step
  obtain ⟨hIn,hψ'⟩ := hD t ht
  have ha := horizon_generator_affine_factor_positive κ' (ψ t)
  have hA : HasDerivAt a (κ (ψ t)*a (ψ t)) (ψ t) := by
    simpa only [κ',Function.comp_apply,hEq _ (Ioo_subset_Icc_self hIn)] using
      horizon_generator_affine_factor_derivative κ' hC (ψ t)
  exact ⟨pt,hIn,the_two_true_native_jets_of_a_horizon_line_with_its_own_scalar_nonaffinity_cancel_exactly_after_the_real_affine_clock_change G κ x v a ψ t
    ha hψ' hA (hx _ hIn) (hv _ hIn pt)⟩

end
end EMClassification

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput
attribute [local instance] actualPathCoverTopology

theorem ClassificationInput.c30r_original_maximal_phase_at_the_explicit_integrated_corner_clock
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(x v:ℝ→SpaceTimeModel)(κ:ℝ→ℝ)(ε:ℝ)(hε:0<ε)
    (fit:∀u∈Ioo (-ε) ε,x u∈(extChartAt STModel p).target)
    (ck:ContinuousOn κ (Icc (-ε) ε))
    (dx:∀u∈Ioo (-ε) ε,HasDerivAt x (v u) u)
    (dv:∀u∈Ioo (-ε) ε,0≤u→HasDerivAt v (κ u • v u-chartGamma (coordTensor H.g p) (x u) (v u) (v u)) u):
    let z:=phaseOut p (x 0,v 0)
    ∃Φ:ℝ→ℝ,Φ=horizonGeneratorAffineClock (fun t=>κ (max (-ε) (min ε t))) ∧ Φ 0=0 ∧ StrictMono Φ ∧ ∀u∈Ico 0 ε,
      Φ u∈H.originalCenteredAffineDomain z ∧ ∃d:ℝ,0<d ∧ H.originalCenteredAffinePhase z (Φ u)=phaseOut p (x u,d • v u):=by
  intro z
  obtain ⟨Φ,l,r,exactClock,z0,mon,el,er,hl,hr,ψ,ψ0,_,right,U,u0,scale,jet⟩:=
    c30r_native_jets_of_the_explicit_integrated_outgoing_corner_clock (coordTensor H.g p) κ x v ε hε ck dx dv
  let B:ℝ→GeodesicState:=fun t=>(x (ψ t),U t)
  let c:=phaseOut p ∘ B
  have start:c 0=z:=by change phaseOut p (x (ψ 0),U 0)=_;rw [ψ0,u0]
  have geo(t:ℝ)(ht:t∈Ico 0 r):H.GeoAt c t:=by
    obtain ⟨_,inside,dpos,dvel⟩:=jet t ⟨hl.trans_le ht.1,ht.2⟩ ht.1
    apply ClassificationInput.geoAt_out (fit _ inside)
    have pair:=dpos.prodMk dvel
    have eq:geodesicField (coordTensor H.g p) (B t)=(U t,-chartGamma (coordTensor H.g p) (x (ψ t)) (U t) (U t)):=
      Prod.ext rfl (chartGamma_geodesic _ _ _)
    rw [eq]
    exact pair
  refine ⟨Φ,exactClock,z0,mon,?_⟩
  intro u hu
  have room:u∈Ioo (-ε) ε:=⟨(neg_lt_zero.mpr hε).trans_le hu.1,hu.2⟩
  have hu':Φ u∈Ico 0 r:=by rw [← z0,er];exact ⟨mon.monotone hu.1,mon hu.2⟩
  obtain ⟨dom,agree⟩:=H.the_whole_outgoing_half_of_a_true_one_sided_affine_geodesic_agrees_with_the_maximal_original_phase_by_gluing_the_genuine_negative_metric_initial_value_solution z r hr c start geo _ hu'
  obtain ⟨a,ap,av⟩:=scale u (Ioo_subset_Icc_self room)
  refine ⟨dom,a,ap,agree.trans ?_⟩
  change phaseOut p (x (ψ (Φ u)),U (Φ u))=_
  rw [right u (Ioo_subset_Icc_self room),av]
end
end EMClassification

open Set Filter Function Metric MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section
private theorem c30r_explicit_affine_clock_uniform_lower_bound (k:ℝ→ℝ)(kc:Continuous k)(M d:ℝ)
    (m0:0≤M)(lower:∀s∈Icc (0:ℝ) d,-M≤k s):
    ∀t∈Icc (0:ℝ) d,t*Real.exp (-M*d)≤horizonGeneratorAffineClock k t:=by
  intro t ht
  have m(s:ℝ)(hs:s∈Icc 0 t):Real.exp (-M*d)≤horizonGeneratorAffineFactor k s:=by
    apply Real.exp_le_exp.mpr
    have comp:=intervalIntegral.integral_mono_on (μ:=volume) hs.1
      (f:=fun _:ℝ=>-M) (g:=k) intervalIntegrable_const (kc.intervalIntegrable _ _)
      (fun x hx=>lower x ⟨hx.1,hx.2.trans (hs.2.trans ht.2)⟩)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at comp
    exact (mul_le_mul_of_nonpos_left (hs.2.trans ht.2) (neg_nonpos.mpr m0)).trans ((mul_comm s (-M)) ▸ comp)
  have integ:Continuous (horizonGeneratorAffineFactor k):=continuous_iff_continuousAt.mpr
    fun t=>(horizon_generator_affine_factor_derivative k kc t).continuousAt
  have bound:=intervalIntegral.integral_mono_on (μ:=volume) ht.1
    (f:=fun _:ℝ=>Real.exp (-M*d)) (g:=horizonGeneratorAffineFactor k)
    intervalIntegrable_const (integ.intervalIntegrable _ _) m
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,horizonGeneratorAffineClock] using bound
end
end EMClassification

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
theorem the_actual_physical_outgoing_corner_foot_has_a_common_positive_affine_radius_on_all_nearby_angles_for_its_own_exponential_together_with_its_own_native_half_face
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}{D:H.OriginalOneSideCornerJetBox p}{b:Bool}{U:Set M}(A:D.ActualPhysicalFootChart b U):
    let V:=OriginalCornerTransversePlane D.axis;let E:=V×ℝ;let j: E→SpaceTimeModel:=extChartAt STModel p ∘ A.flow;let W:E:=(0,1)
    let Q:=D.actualAngularLipImmersion
    let e:=extChartAt STModel p
    ∃d>0,∃a>0,∀y:V,‖y‖<d→∀s∈Ioo (0:ℝ) a,
      ∃u∈Ioo (0:ℝ) d,A.flow (y,u)∈closure U ∩ (if b then H.HplusClosed else H.HminusClosed) ∧
        H.actualExpBase (Q y,chartBackward p (Q y) (s • fderiv ℝ j (y,0) W))=A.flow (y,u):=by
  intro V E j W Q e₀
  let G:=coordTensor H.g p
  let e:=extChartAt STModel p
  obtain ⟨κ,K⟩:=A.the_true_native_foot_of_each_physical_bifurcate_face_owns_a_single_smooth_nonaffinity_for_its_own_clock_and_its_true_pregeodesic_equation_extends_to_the_whole_closed_half_including_the_original_corner
  have R:=A.each_true_corner_foot_writer_is_really_a_rank_three_immersion_in_its_original_physical_chart_and_its_clock_annihilates_all_tangent_vectors_on_the_original_closed_side
  have nr:∀ᶠ v:E in 𝓝 0,ContDiffAt ℝ ∞ κ v ∧ ContDiffAt ℝ ∞ j v ∧ (0≤v.2→immersionA G j v W=κ v • fderiv ℝ j v W) ∧ j v∈e.target:=by
    filter_upwards [K,R] with v kc rc
    exact ⟨kc.1,kc.2.1,kc.2.2,e.map_source rc.1⟩
  let B:=|κ 0|+1
  have BP:0<B:=by dsimp [B];positivity
  have low:-B<κ 0:=by have h:=neg_abs_le (κ (0:E));dsimp [B];linarith
  have lower:∀ᶠ w:E in 𝓝 0,-B<κ w:=K.self_of_nhds.1.continuousAt.eventually (Ioi_mem_nhds low)
  have lip:∀ᶠ w:E in 𝓝 0,A.flow (w.1,0)=Q w.1:=(continuous_fst.tendsto (0:E)).eventually A.lip
  obtain ⟨r,rp,full⟩:=Metric.mem_nhds_iff.mp (nr.and (lower.and (A.side_face.and (R.and lip))))
  have inside:=fun {w:E}(hw:w∈ball 0 r)=>(full hw).1
  let d:=r/2
  have dp:0<d:=half_pos rp
  let m:=Real.exp (-B*d)
  have mp:0<m:=Real.exp_pos _
  refine ⟨d,dp,(d/2)*m,mul_pos (half_pos dp) mp,?_⟩
  intro y hy
  let v:=fun t:ℝ=>fderiv ℝ j (y,t) W
  let z:=phaseOut p (j (y,0),v 0)
  have room(t:ℝ)(ht:t∈Icc (-d) d):(y,t)∈ball (0:E) r:=by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (hy.trans (half_lt_self rp)) ((abs_le.mpr ht).trans_lt (half_lt_self rp))
  let line:=fun t:ℝ=>(y,t)
  have good(t:ℝ)(ht:t∈Icc (-d) d):ContDiffAt ℝ ∞ κ (y,t) ∧ ContDiffAt ℝ ∞ j (y,t) ∧ (0≤t→immersionA G j (y,t) W=κ (y,t) • v t) ∧ j (y,t)∈e.target:=by
    apply inside
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (hy.trans (half_lt_self rp)) ((abs_le.mpr ht).trans_lt (half_lt_self rp))
  have dl(t:ℝ):HasDerivAt line W t:=(hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
  have ck:ContinuousOn (κ ∘ line) (Icc (-d) d):=fun t ht=>((good t ht).1.continuousAt.comp (f:=line) (dl t).continuousAt).continuousWithinAt
  have ph:∃Φ:ℝ→ℝ,Φ=horizonGeneratorAffineClock (fun t=>κ (y,max (-d) (min d t))) ∧ Φ 0=0 ∧ StrictMono Φ ∧ ∀u∈Ico 0 d,
      Φ u∈H.originalCenteredAffineDomain z ∧ ∃a:ℝ,0<a ∧ H.originalCenteredAffinePhase z (Φ u)=phaseOut p (j (y,u),a • v u):=by
    apply H.c30r_original_maximal_phase_at_the_explicit_integrated_corner_clock p (j ∘ line) v (κ ∘ line) d dp (fun t ht=>(good t (Ioo_subset_Icc_self ht)).2.2.2) ck
    · intro t ht
      exact ((good t (Ioo_subset_Icc_self ht)).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dl t)
    · intro t ht pos
      obtain ⟨_,reg,pre,_⟩:=good t (Ioo_subset_Icc_self ht)
      have jdiff:DifferentiableAt ℝ (fderiv ℝ j) (y,t):=(reg.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
      have h:HasDerivAt v (fderiv ℝ (fderiv ℝ j) (y,t) W W) t:=by
        let B:E→(E→L[ℝ]SpaceTimeModel):=fderiv ℝ j
        let dB:E→L[ℝ](E→L[ℝ]SpaceTimeModel):=fderiv ℝ B (line t)
        let ev:(E→L[ℝ]SpaceTimeModel)→L[ℝ]SpaceTimeModel:=ContinuousLinearMap.apply ℝ SpaceTimeModel W
        have exactB:HasFDerivAt B dB (line t):=jdiff.hasFDerivAt
        have db:HasDerivAt (B ∘ line) (dB W) t:=HasFDerivAt.comp_hasDerivAt (l:=B) (l':=dB) (f:=line) (f':=W) t exactB (dl t)
        change HasDerivAt (ev ∘ (B ∘ line)) (ev (dB W)) t
        exact HasFDerivAt.comp_hasDerivAt (l:=ev) (f:=B ∘ line) (f':=dB W) t ev.hasFDerivAt db
      have eq:fderiv ℝ (fderiv ℝ j) (y,t) W W+chartGamma G (j (y,t)) (v t) (v t)=κ (y,t) • v t:=
        (immersionSecond_apply G j (y,t) W W).symm.trans ((immersionSecond_diagonal G j (y,t) W).trans (pre pos))
      exact h.congr_deriv (eq_sub_iff_add_eq.mpr eq)
  obtain ⟨Φ,explicit,z0,mono,values⟩:=ph
  let clamp:=fun t:ℝ=>max (-d) (min d t)
  have ch(t:ℝ):clamp t∈Icc (-d) d:=⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have cont:Continuous (fun t:ℝ=>κ (y,clamp t)):=continuousOn_univ.mp
    (ck.comp ((continuous_const.max (continuous_const.min continuous_id)).continuousOn) (fun t _=>ch t))
  have bound:=c30r_explicit_affine_clock_uniform_lower_bound (fun t:ℝ=>κ (y,clamp t)) cont B d BP.le
    (fun t _=>(full (room (clamp t) (ch t))).2.1.le)
  have fullC:Continuous Φ:=by rw [explicit];exact continuous_iff_continuousAt.mpr (fun t=>(horizon_generator_affine_clock_derivative _ cont t).continuousAt)
  have hd:d/2∈Icc (0:ℝ) d:=⟨(half_pos dp).le,(half_lt_self dp).le⟩
  have top:d/2*m≤Φ (d/2):=by rw [explicit];exact bound _ hd
  intro s hs
  obtain ⟨u,hu,su⟩:=intermediate_value_Icc (a:=0) (b:=d/2) hd.1 fullC.continuousOn
    (show s∈Icc (Φ 0) (Φ (d/2)) from ⟨by rw [z0];exact hs.1.le,hs.2.le.trans top⟩)
  have up:0<u:=lt_of_le_of_ne hu.1 (fun h=>by rw [←h,z0] at su;exact hs.1.ne su)
  have ud:u<d:=hu.2.trans_lt (half_lt_self dp)
  have ut:=room u ⟨(neg_nonpos.mpr dp.le).trans up.le,ud.le⟩
  have orig:=full (room 0 ⟨neg_nonpos.mpr dp.le,dp.le⟩)
  have face: A.flow (y,u)∈closure U ∩ (if b then H.HplusClosed else H.HminusClosed):=(full ut).2.2.1 up
  obtain ⟨dom,a,ap,flight⟩:=values u ⟨up.le,ud⟩
  have ego:=H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar z (Φ u) dom
  have in₀:A.flow (y,0)∈e.source:=orig.2.2.2.1.1
  have inu:A.flow (y,u)∈e.source:=(full ut).2.2.2.1.1
  have ph₀:z.1=Q y:=(e.left_inv in₀).trans orig.2.2.2.2
  have match₀:z.2=chartBackward p (Q y) (v 0):=by
    change mfderiv STModel STModel e.symm (e (A.flow (y,0))) (v 0)=_
    rw [show A.flow (y,0)=Q y from orig.2.2.2.2]
    rfl
  have endp:(H.originalCenteredAffinePhase z (Φ u)).1=A.flow (y,u):=(congrArg Prod.fst flight).trans (e.left_inv inu)
  refine ⟨u,⟨up,ud⟩,face,?_⟩
  have hh:=ego.2.trans endp
  rw [su,ph₀,match₀] at hh
  rw [map_smul]
  change H.actualExpBase (Q y,s • chartBackward p (Q y) (v 0))=A.flow (y,u)
  exact hh
end ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart
end
end EMClassification

#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.ActualPhysicalFootChart.the_actual_physical_outgoing_corner_foot_has_a_common_positive_affine_radius_on_all_nearby_angles_for_its_own_exponential_together_with_its_own_native_half_face
