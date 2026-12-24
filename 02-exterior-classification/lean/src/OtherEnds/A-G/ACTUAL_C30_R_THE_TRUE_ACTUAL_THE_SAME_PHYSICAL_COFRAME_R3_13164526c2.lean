import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A strictly signed limit on a compact locus of original unit cones
gives a whole open tube with the same lower bound. The defining two inequalities
are weak; deleting the null directions would invalidate this compactness argument. -/
private theorem originalBoundaryUnitConeUniform
    {X E:Type*}[TopologicalSpace X][NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (K:Set X)(kc:IsCompact K)(g w:X×E→ℝ)(gc:Continuous g)(wc:Continuous w)(a:E→L[ℝ]ℝ)
    (edge:∀x∈K,∀v,‖v‖=1→g (x,v)≤0→w (x,v)≤0→0<a v) :
    ∃ U:Set X,IsOpen U ∧ K⊆U ∧ ∃ ε>0,∀x∈U,∀v,‖v‖=1→g (x,v)≤0→w (x,v)≤0→ε<a v:=by
  let S:=((K×ˢMetric.sphere (0:E) 1)∩{q|g q≤0})∩{q|w q≤0}
  have sc:IsCompact S:=((kc.prod (isCompact_sphere _ _)).inter_right (isClosed_le gc continuous_const)).inter_right (isClosed_le wc continuous_const)
  have nn:{ε:ℝ|0<ε ∧ ∀q:X×E,q∈S→ε<a q.2}.Nonempty:=by
    by_cases h:S.Nonempty
    · obtain ⟨q,hq,low⟩:=sc.exists_isMinOn h (a.continuous.comp continuous_snd).continuousOn
      have un:‖q.2‖=1:=by simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero] using hq.1.1.2
      have p:=edge q.1 hq.1.1.1 q.2 un hq.1.2 hq.2
      exact ⟨a q.2/2,half_pos p,fun z hz=>(half_lt_self p).trans_le (low hz)⟩
    · exact ⟨1,zero_lt_one,fun z hz=>(h ⟨z,hz⟩).elim⟩
  obtain ⟨ε,εp,small⟩:=nn
  let W:Set (X×E):={q|0<g q}∪{q|0<w q}∪{q|ε<a q.2}
  have op:IsOpen W:=((isOpen_lt continuous_const gc).union (isOpen_lt continuous_const wc)).union (isOpen_lt continuous_const (a.continuous.comp continuous_snd))
  have contains:K×ˢMetric.sphere (0:E) 1 ⊆ W:=by
    intro q h
    rcases lt_or_ge 0 (g q) with v|v
    · exact Or.inl (Or.inl v)
    rcases lt_or_ge 0 (w q) with z|z
    · exact Or.inl (Or.inr z)
    exact Or.inr (small q ⟨⟨h,v⟩,z⟩)
  obtain ⟨U,V,uo,_,uk,vS,all⟩:=generalized_tube_lemma kc (isCompact_sphere _ _) op contains
  refine ⟨U,uo,uk,ε,εp,?_⟩
  intro x hx v uv gg ww
  have h:v∈Metric.sphere (0:E) 1:=by simpa only [Metric.mem_sphere,dist_eq_norm,sub_zero] using uv
  have Wv:=all (show (x,v)∈U×ˢV from ⟨hx,vS h⟩)
  rcases Wv with (q|q)|q
  · exact (not_lt_of_ge gg q).elim
  · exact (not_lt_of_ge ww q).elim
  · exact q

/-- These are the actual derivatives of the two scalar readers, not entries
assigned to a metric whose time column merely happens to be timelike. -/
private theorem originalBalancedTwoLogDifferentiate
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (A B:E→ℝ)(a b:E→L[ℝ]ℝ)(ad:HasFDerivAt A a 0)(bd:HasFDerivAt B b 0)
    (r κ:ℝ)(rp:0<r)(atA:A 0=r)(atB:B 0=r):
    fderiv ℝ (fun v=>(Real.log (A v)-Real.log (B v))/(2*κ)) 0 =
      r⁻¹ • ((2*κ)⁻¹ • (a-b)) ∧
    fderiv ℝ (fun v=> -(Real.log (A v)+Real.log (B v))/2) 0 =
      r⁻¹ • ((-(2:ℝ)⁻¹) • (a+b)):=by
  have al:HasFDerivAt (fun v=>Real.log (A v)) (r⁻¹ • a) 0:=by
    simpa only [atA] using ad.log (atA.trans_ne rp.ne')
  have bl:HasFDerivAt (fun v=>Real.log (B v)) (r⁻¹ • b) 0:=by
    simpa only [atB] using bd.log (atB.trans_ne rp.ne')
  have t:=((al.sub bl).const_smul ((2*κ)⁻¹)).fderiv
  have u:=((al.add bl).const_smul (-(2:ℝ)⁻¹)).fderiv
  constructor
  · calc
      _ = (2*κ)⁻¹ • (r⁻¹ • a-r⁻¹ • b) := by
        have eq:(fun v=>(Real.log (A v)-Real.log (B v))/(2*κ))=
            (2*κ)⁻¹ • ((fun v=>Real.log (A v))-(fun v=>Real.log (B v))) := by
          funext v
          change (Real.log (A v)-Real.log (B v))/(2*κ)=(2*κ)⁻¹*(Real.log (A v)-Real.log (B v))
          exact div_eq_inv_mul _ _
        rw [eq];exact t
      _ = _ := by ext v; simp only [_root_.smul_apply,_root_.sub_apply,smul_eq_mul];ring
  · calc
      _ = (-(2:ℝ)⁻¹) • (r⁻¹ • a+r⁻¹ • b) := by
        have eq:(fun v=> -(Real.log (A v)+Real.log (B v))/2)=(fun v=>(-(2:ℝ)⁻¹) • (Real.log (A v)+Real.log (B v))) := by
          funext q; simp only [smul_eq_mul,div_eq_inv_mul];ring
        rw [eq];exact u
      _ = _ := by ext v; simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul];ring

/-- C30R §§5,7. At balance use the original A,B,angular normal coordinates.
Their time covector is dual to k-n *on the genuine zero face*; away from
that face it need not be dual to the time vector. Compactness of the actual
unit null cone keeps its dual aperture, and the two explicit logarithmic
derivatives lose the same factor 1/r. No unproved causal bound on dt
and no finiteness assumption on the S₁ height are consumed. -/
theorem ClassificationInput.the_actual_two_logarithmic_readers_in_a_normal_corner_frame_have_a_uniform_physical_future_covector_aperture_and_a_bounded_logarithmic_radius_ratio_near_the_entire_compact_balanced_face
    (H:ClassificationInput (M:=M) (S:=S)) {X Y:Type*}[TopologicalSpace X]
    [NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y]
    (K:Set X)(kc:IsCompact K)(κ:ℝ)(kp:0<κ)
    (F:X→(ℝ×ℝ×Y)→M)(A B:M→ℝ) :
    let E:=ℝ×ℝ×Y
    let da:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
    let db: E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
    let j:=fun x:X=>F x 0
    let D:(x:X)→E→L[ℝ]TVec (j x):=fun x=>mfderiv 𝓘(ℝ,E) STModel (F x) 0
    let g:=fun w:X×E=>H.g (j w.1) (D w.1 w.2) (D w.1 w.2)
    let f:=fun w:X×E=>H.g (j w.1) (D w.1 w.2) (H.timeDirection (j w.1))
    Continuous g→Continuous f→
    (∀x∈K,Injective (D x) ∧
      let k:=D x (1,(0,0))
      let n:=D x (0,(1,0))
      H.g (j x) k k=0 ∧ H.g (j x) n n=0 ∧
      0<H.g (j x) k n ∧ FutureCausal H.g H.timeDirection (j x) k ∧
      FutureCausal H.g H.timeDirection (j x) (-n) ∧
      ∀y:Y,H.g (j x) (D x (0,(0,y))) k=0 ∧ H.g (j x) (D x (0,(0,y))) n=0) →
    ∃ U:Set X,IsOpen U ∧ K⊆U ∧ ∃ c>0,∃ C>0,
      ∀x∈U,∀r:ℝ,0<r→A (j x)=r→B (j x)=r→
      HasFDerivAt (A ∘ F x) da 0→HasFDerivAt (B ∘ F x) db 0→
      let T:=fderiv ℝ (fun v:E=>(Real.log (A (F x v))-Real.log (B (F x v)))/(2*κ)) 0
      let R:=fderiv ℝ (fun v:E=> -(Real.log (A (F x v))+Real.log (B (F x v)))/2) 0
      Metric.ball T (c*‖T‖)⊆{L:E→L[ℝ]ℝ|∀v:E,FutureCausal H.g H.timeDirection (j x) (D x v)→0<L v} ∧ ‖R‖≤C*‖T‖:=by
  classical
  intro E da db j D g f gc fc frame
  let α:E→L[ℝ]ℝ:=(2*κ)⁻¹ • (da-db)
  let β:E→L[ℝ]ℝ:=(-(2:ℝ)⁻¹) • (da+db)
  have dk:0<(2*κ)⁻¹:=inv_pos.mpr (mul_pos (by norm_num) kp)
  have αv(v:E):α v=(2*κ)⁻¹*(v.1-v.2.1):=rfl
  have αnz:α≠0:=by
    intro eq
    have h:=congrArg (fun h:E→L[ℝ]ℝ=>h (1,(0,0))) eq
    rw [αv] at h
    exact dk.ne' (show (2*κ)⁻¹=0 by simpa using h)
  have edge:∀x∈K,∀v:E,‖v‖=1→g (x,v)≤0→f (x,v)≤0→0<α v:=by
    intro x xk v unit gv fv
    let p:=j x
    let k:=D x (1,(0,0))
    let n:=D x (0,(1,0))
    let s:=D x (0,(0,v.2.2))
    let w:=D x v
    obtain ⟨inj,kk,nn,kn,fut,past,orth⟩:=frame x xk
    change H.g p k k=0 at kk
    change H.g p n n=0 at nn
    change 0<H.g p k n at kn
    have nzero:v≠0:=by intro zero;rw [zero,norm_zero] at unit;exact zero_ne_one unit
    have wn:w≠0:=fun e=>nzero (inj (e.trans (map_zero (D x)).symm))
    have sym:H.g p n k=H.g p k n:=by
      obtain ⟨_,b⟩:=H.lorentz p;rw [b n k,b k n];simp only [mul_comm]
    have split:w=v.1 • k+v.2.1 • n+s:=by
      have parts:v=v.1 • ((1,(0,0)):E)+v.2.1 • ((0,(1,0)):E)+(0,(0,v.2.2)):=by
        apply Prod.ext
        · change v.1=v.1*1+v.2.1*0+0
          ring
        · apply Prod.ext
          · change v.2.1=v.1*0+v.2.1*1+0
            ring
          · change v.2.2=v.1 • (0:Y)+v.2.1 • (0:Y)+v.2.2
            simp
      have equality:=congrArg (fun a:E=>D x a) parts
      simpa only [map_add,map_smul] using equality
    have sq:H.g p (k-n) (k-n)<0:=by
      simp only [map_sub,sub_apply,kk,nn,sym]
      linarith only [kn]
    have tobs:H.g p (k-n) (H.timeDirection p)<0:=by
      have past':H.g p (-n) (H.timeDirection p)<0:=past.2
      simp only [map_neg,neg_apply] at past'
      simp only [map_sub,sub_apply]
      linarith only [fut.2,past']
    have actual:H.g p w (k-n)<0:=by
      by_contra! rev
      have notzero:H.g p w (k-n)≠0:=fun eq=>
        (not_le_of_gt sq) (actualLorentz_causalPerp_nonnegative H.g H.lorentz p w (k-n) wn gv eq)
      have revp:0<H.g p w (k-n):=lt_of_le_of_ne rev notzero.symm
      have obs:H.g p (-w) (k-n)<0:=by simpa only [map_neg,neg_apply] using neg_lt_zero.mpr revp
      have cg:H.g p (-w) (-w)≤0:=by simpa only [map_neg,neg_apply,neg_neg] using gv
      have bad:=H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction p (-w) (k-n) ⟨sq,tobs⟩ cg obs
      have wrong:H.g p (-w) (H.timeDirection p)<0:=bad.2
      simp only [map_neg,neg_apply] at wrong
      exact (not_lt_of_ge fv) (neg_lt_zero.mp wrong)
    have ow:H.g p s k=0 ∧ H.g p s n=0:=orth v.2.2
    have sharp:H.g p w (k-n)=(v.2.1-v.1)*H.g p k n:=by
      rw [split]
      simp only [map_sub,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,kk,nn,sym,ow.1,ow.2]
      ring
    rw [sharp] at actual
    have vv:v.2.1-v.1<0:=by
      by_contra! other
      exact (not_lt_of_ge (mul_nonneg other kn.le)) actual
    exact (αv v).symm ▸ mul_pos dk (sub_pos.mpr (sub_neg.mp vv))
  obtain ⟨U,uo,uK,ε,ep,margin⟩:=originalBoundaryUnitConeUniform K kc g f gc fc α edge
  have na:0<‖α‖:=norm_pos_iff.mpr αnz
  let c:=ε/(2*‖α‖)
  let C:=‖β‖/‖α‖+1
  have cp:0<c:=div_pos ep (mul_pos (by norm_num) na)
  have Cp:0<C:=by dsimp [C];positivity
  refine ⟨U,uo,uK,c,cp,C,Cp,?_⟩
  intro x xu r rp atA atB ad bd T R
  obtain ⟨t,rho⟩:=originalBalancedTwoLogDifferentiate (A ∘ F x) (B ∘ F x) da db ad bd r κ rp atA atB
  change T=r⁻¹ • α at t
  change R=r⁻¹ • β at rho
  have rt:0<r⁻¹:=inv_pos.mpr rp
  have nt:‖T‖=r⁻¹*‖α‖:=by rw [t,norm_smul,Real.norm_of_nonneg rt.le]
  have nr:‖R‖=r⁻¹*‖β‖:=by rw [rho,norm_smul,Real.norm_of_nonneg rt.le]
  have ce:c*‖α‖=ε/2:=by dsimp [c];field_simp
  have ce':c*‖T‖=r⁻¹*(ε/2):=by rw [nt,←ce];ring
  constructor
  · intro L bl v future
    have vp:0<‖v‖:=by
      apply norm_pos_iff.mpr
      intro e
      have f0:H.g (j x) (D x v) (H.timeDirection (j x))<0:=future.2
      rw [e,map_zero,map_zero,_root_.zero_apply] at f0
      exact (lt_irrefl (0:ℝ)) f0
    let u:=‖v‖⁻¹ • v
    have lp:0<‖v‖⁻¹:=inv_pos.mpr vp
    have un:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_of_nonneg lp.le,inv_mul_cancel₀ vp.ne']
    have ug:g (x,u)≤0:=by
      change H.g (j x) (D x (‖v‖⁻¹ • v)) (D x (‖v‖⁻¹ • v))≤0
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos lp.le (mul_nonpos_of_nonneg_of_nonpos lp.le future.1)
    have uf:f (x,u)≤0:=by
      change H.g (j x) (D x (‖v‖⁻¹ • v)) (H.timeDirection (j x))≤0
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos lp.le future.2.le
    have good:=margin x xu u un ug uf
    have sm:‖L-T‖<r⁻¹*(ε/2):=by
      have raw:dist L T<c*‖T‖:=bl
      exact (dist_eq_norm L T).symm.trans_lt (raw.trans_eq ce')
    have bound:=ContinuousLinearMap.le_opNorm (L-T) u
    rw [un,mul_one] at bound
    have B':-(‖L-T‖)≤(L u-T u):=by
      have al:|L u-T u|≤‖L-T‖:=by simpa only [_root_.sub_apply,Real.norm_eq_abs] using bound
      exact (abs_le.mp al).1
    have tu:T u=r⁻¹*α u:=by rw [t];rfl
    have positive:0<L u:=by
      rw [tu] at B'
      have g':r⁻¹*ε<r⁻¹*α u:=mul_lt_mul_of_pos_left good rt
      have half:r⁻¹*(ε/2)<r⁻¹*ε:=mul_lt_mul_of_pos_left (half_lt_self ep) rt
      linarith only [B',sm,g',half]
    change 0<L (‖v‖⁻¹ • v) at positive
    rw [map_smul,smul_eq_mul] at positive
    by_contra! notpos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos lp.le notpos)) positive
  · rw [nr,nt]
    have b:‖β‖≤C*‖α‖:=by
      dsimp [C];rw [add_mul,div_mul_cancel₀ _ na.ne',one_mul];linarith
    nlinarith only [mul_le_mul_of_nonneg_left b rt.le]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_two_logarithmic_readers_in_a_normal_corner_frame_have_a_uniform_physical_future_covector_aperture_and_a_bounded_logarithmic_radius_ratio_near_the_entire_compact_balanced_face
