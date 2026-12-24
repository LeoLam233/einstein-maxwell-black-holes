import C30RTod5OneFiniteCoverOfTheActualMixedAngularComponentPaysTheSameRelativeClockOnItsEntireTrueStationaryTailR3
import TOD6_OTHER_END_ACTUAL_TWO_GENUINE_FUTURE_TIMELIKE_OBSERVERS_TEST_THE_SAME_ORIGINAL_CAUSAL_TIME_ORIENTATION_FOR_EVERY_VECTOR_IN_THE_CLOSED_LIGHT_CONE_R2
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A metric can be completed through an unattained corner in the
label room, but its zero point is not asserted to lie in M. Only on
the positive quadrant do we read a real derivative and compare with
the original spacetime cone. Its orientation comes from the actual
future timelike image of the normal difference there. -/
theorem c30rTod5_a_true_completed_normal_block_and_positive_side_physical_orientation_pay_the_same_log_clock_on_a_missing_corner
    (H:ClassificationInput (M:=M) (S:=S))
    {X:Type*} [TopologicalSpace X] (K:Set X) (kc:IsCompact K)
    (G:X→C30RTod5BalancedNormalCoord→L[ℝ]C30RTod5BalancedNormalCoord→L[ℝ]ℝ)
    (gc:Continuous (fun z:X×C30RTod5BalancedNormalCoord=>G z.1 z.2 z.2))
    (wc:Continuous (fun z:X×C30RTod5BalancedNormalCoord=>G z.1 z.2 (1,(-1,0))))
    (zero:∀x∈K,∃ν>0,∃γ:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ,
       (∀y,y≠0→0<γ y y) ∧
       ∀u v:C30RTod5BalancedNormalCoord,
         G x u v=ν*(u.1*v.2.1+u.2.1*v.1)+γ u.2.2 v.2.2)
    (κ:ℝ) (kp:0<κ) (t ρ:M→ℝ) (W:X→C30RTod5BalancedNormalCoord→M) :
    let E:=C30RTod5BalancedNormalCoord
    let a:E→L[ℝ]ℝ:=(2*κ)⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ (ℝ×(ℝ×ℝ)))-
      (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×(ℝ×ℝ))))
    let b:E→L[ℝ]ℝ:= (-(2:ℝ)⁻¹) • ((ContinuousLinearMap.fst ℝ ℝ (ℝ×(ℝ×ℝ)))+
      (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×(ℝ×ℝ))))
    ∃ U:Set X,IsOpen U ∧ K⊆U ∧ ∃ m>0,∃ C>0,∀x∈U,∀r:ℝ,0<r→
      let p:=W x 0
      let J:=mfderiv 𝓘(ℝ,E) STModel (W x) 0
      let l:=fun q:M=> -Real.log (ρ q)
      (∀u v:E,H.g p (J u) (J v)=G x u v) →
      H.g p (J (1,(-1,0))) (J (1,(-1,0)))<0 →
      H.g p (J (1,(-1,0))) (H.timeDirection p)<0 →
      ContMDiffAt STModel RModel ∞ t p→ContMDiffAt STModel RModel ∞ l p→
      MDifferentiableAt 𝓘(ℝ,E) STModel (W x) 0→Bijective J→
      fderiv ℝ (t∘W x) 0=r⁻¹ • a→fderiv ℝ (l∘W x) 0=r⁻¹ • b→
      C30RTod5ActualMixedDiagonalPrice H t ρ m C p := by
  classical
  intro E a b
  let n:E:=(1,(-1,0))
  have ak:0<(2*κ)⁻¹:=inv_pos.mpr (mul_pos zero_lt_two kp)
  have ar(u:E):a u=(2*κ)⁻¹*(u.1-u.2.1):=rfl
  have aNZ : a≠0 := by
    intro h
    have h' := congrArg (fun u:E→L[ℝ]ℝ=>u (1,(0,0))) h
    rw [ar] at h'
    exact ak.ne' (by simpa only [sub_zero,mul_one,ContinuousLinearMap.zero_apply] using h')
  let Q:=fun z:X×E=>G z.1 z.2 z.2
  let w:=fun z:X×E=>G z.1 z.2 n
  have price : ∀ x∈K,∀u:E,‖u‖=1→Q (x,u)≤0→w (x,u)≤0→0<a u := by
    intro x xK u un uq uw
    obtain ⟨ν,νp,γ,γpos,g⟩:=zero x xK
    have uw' : ν*(u.2.1-u.1)≤0 := by
      change G x u n≤0 at uw
      rw [g] at uw
      simpa only [n,mul_neg,neg_mul,mul_one,ContinuousLinearMap.map_zero,
        ContinuousLinearMap.zero_apply,add_zero,sub_eq_add_neg,add_comm] using uw
    have ge:u.2.1≤u.1:=sub_nonpos.mp (nonpos_of_mul_nonpos_right uw' νp)
    rcases ge.eq_or_lt with e|e
    · have a0 : 0≤γ u.2.2 u.2.2 := by
        by_cases Z:u.2.2=0
        · simp [Z]
        · exact (γpos _ Z).le
      change G x u u≤0 at uq
      rw [g,e] at uq
      have eq : ν*(u.1*u.1+u.1*u.1)=2*ν*u.1^2:=by ring
      rw [eq] at uq
      have aa : 0≤2*ν*u.1^2:=mul_nonneg (mul_nonneg zero_le_two νp.le) (sq_nonneg _)
      have h : u.1=0 := by
        by_contra Z
        have poss:0<2*ν*u.1^2:=mul_pos (mul_pos zero_lt_two νp) (sq_pos_of_ne_zero Z)
        linarith only [uq,a0,poss]
      have hz : u.2.2=0:=by
        by_contra Z
        have poss:=γpos _ Z
        linarith only [uq,aa,poss]
      have u0:u=0:=Prod.ext h (Prod.ext (e.trans h) hz)
      rw [u0,norm_zero] at un
      exact (zero_ne_one un).elim
    · rw [ar]
      exact mul_pos ak (sub_pos.mpr e)
  let S:=((K×ˢMetric.sphere (0:E) 1)∩{q|Q q≤0})∩{q|w q≤0}
  have SC:IsCompact S:=((kc.prod (isCompact_sphere _ _)).inter_right (isClosed_le gc continuous_const)).inter_right
    (isClosed_le wc continuous_const)
  obtain ⟨δ,δp,below⟩: ∃ δ>0,∀q∈S,δ<a q.2 := by
    by_cases N:S.Nonempty
    · obtain ⟨q,Sq,min⟩:=SC.exists_isMinOn N (a.continuous.comp continuous_snd).continuousOn
      have norm:‖q.2‖=1:=by
        have e : dist q.2 (0:E)=1:=Sq.1.1.2
        exact (dist_zero_right q.2).symm.trans e
      have low:=price q.1 Sq.1.1.1 q.2 norm Sq.1.2 Sq.2
      exact ⟨a q.2/2,half_pos low,fun z hz=>(half_lt_self low).trans_le (min hz)⟩
    · exact ⟨1,zero_lt_one,fun q h=>(N ⟨q,h⟩).elim⟩
  let O:Set (X×E):={z|0<Q z}∪{z|0<w z}∪{z|δ<a z.2}
  have oo:IsOpen O:=((isOpen_lt continuous_const gc).union (isOpen_lt continuous_const wc)).union
    (isOpen_lt continuous_const (a.continuous.comp continuous_snd))
  have all:K×ˢMetric.sphere (0:E) 1⊆O:=by
    intro q h
    rcases lt_or_ge 0 (Q q) with j|j
    · exact Or.inl (Or.inl j)
    rcases lt_or_ge 0 (w q) with l|l
    · exact Or.inl (Or.inr l)
    exact Or.inr (below q ⟨⟨h,j⟩,l⟩)
  obtain ⟨U,V,Uo,_,KU,UV,small⟩:=generalized_tube_lemma kc (isCompact_sphere _ _) oo all
  have nA:0<‖a‖:=norm_pos_iff.mpr aNZ
  let m:=δ/(2*‖a‖)
  let C:=‖b‖/‖a‖+1
  have mp:0<m:=div_pos δp (mul_pos zero_lt_two nA)
  have Cp:0<C:=by dsimp [C];positivity
  refine ⟨U,Uo,KU,m,mp,C,Cp,?_⟩
  intro x xU r rp p J l g Phys frow ts ls ws bij dT dL
  let J₁ : E→L[ℝ]TVec p:=J
  let T:=fderiv ℝ (t∘W x) 0
  let L:=fderiv ℝ (l∘W x) 0
  have tNZ:T≠0:=by
    change fderiv ℝ (t∘W x) 0≠0
    rw [dT]
    exact smul_ne_zero (inv_pos.mpr rp).ne' aNZ
  have nT:‖T‖=r⁻¹*‖a‖:=by change ‖fderiv ℝ (t∘W x) 0‖=_;rw [dT,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le]
  have nL:‖L‖=r⁻¹*‖b‖:=by change ‖fderiv ℝ (l∘W x) 0‖=_;rw [dL,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le]
  have nm:m*‖T‖=r⁻¹*(δ/2):=by rw [nT];dsimp [m];field_simp <;> ring
  refine ⟨ts,ls,W x,rfl,ws,bij,tNZ,?_,?_⟩
  · intro A Aa v future
    change FutureCausal H.g H.timeDirection p (J₁ v) at future
    have leftNeg (u v:TVec p):H.g p (-u) v=-(H.g p u v):=by
      exact congrArg (fun A:TVec p→L[ℝ]ℝ=>A v) ((H.g p).map_neg u)
    have rightNeg (u v:TVec p):H.g p u (-v)=-(H.g p u v):=(H.g p u).map_neg v
    have nz:v≠0:=by
      intro e
      have eJ : J₁ v=(0:TVec p):=e ▸ J₁.map_zero
      have no : H.g p (J₁ v) (H.timeDirection p)<0 := future.2
      have eqZero:H.g p (0:TVec p) (H.timeDirection p)=0 :=
        (congrArg (fun A:TVec p→L[ℝ]ℝ=>A (H.timeDirection p)) ((H.g p).map_zero))
      exact (lt_irrefl (0:ℝ)) (by simpa only [eJ,eqZero] using no)
    have nv:0<‖v‖:=norm_pos_iff.mpr nz
    let u:=‖v‖⁻¹ • v
    have norm:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr nv).le,inv_mul_cancel₀ nv.ne']
    have F:(H.g p) (J₁ v) (J₁ n)<0 := by
      by_contra! not
      have VNZ:J₁ v≠0 := fun hz=>nz (bij.injective (hz.trans (map_zero J₁).symm))
      have jnz:H.g p (J₁ v) (J₁ n)≠0 := fun h=>
        (not_le_of_gt Phys) (actualLorentz_causalPerp_nonnegative H.g H.lorentz p (J₁ v) (J₁ n) VNZ future.1 h)
      have pp:0<H.g p (J₁ v) (J₁ n) := lt_of_le_of_ne not jnz.symm
      have cc:H.g p (-J₁ v) (-J₁ v)≤0:=by rw [leftNeg,rightNeg,neg_neg];exact future.1
      have nn:H.g p (-J₁ v) (J₁ n)<0 := by rw [leftNeg];exact neg_lt_zero.mpr pp
      have f := H.the_true_future_causal_cone_test_for_a_nonzero_causal_vector_is_unchanged_when_the_given_future_timelike_observer_is_replaced_by_the_original_global_time_direction p (-J₁ v) (J₁ n) ⟨Phys,frow⟩ cc nn
      have Hsgn:=f.2
      rw [leftNeg] at Hsgn
      exact (not_lt_of_ge future.2.le) (neg_lt_zero.mp Hsgn)
    have Qu:Q (x,u)≤0 :=by
      change G x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)≤0
      have h:=g (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)
      change H.g p (J₁ (‖v‖⁻¹ • v)) (J₁ (‖v‖⁻¹ • v))=G x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at h
      rw [←h]
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr nv).le
        (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr nv).le future.1)
    have wu:w (x,u)≤0 :=by
      change G x (‖v‖⁻¹ • v) n≤0
      have h:=g (‖v‖⁻¹ • v) n
      change H.g p (J₁ (‖v‖⁻¹ • v)) (J₁ n)=G x (‖v‖⁻¹ • v) n at h
      rw [←h]
      simp only [map_smul,smul_apply,smul_eq_mul]
      exact (mul_neg_of_pos_of_neg (inv_pos.mpr nv) F).le
    have US:u∈Metric.sphere (0:E) 1:= (dist_zero_right u).trans norm
    have Au:δ<a u := by
      rcases small (show (x,u)∈U×ˢV from ⟨xU,UV US⟩) with (no|no)|yes
      · exact (no.not_ge Qu).elim
      · exact (no.not_ge wu).elim
      · exact yes
    have bound:‖A-T‖<r⁻¹*(δ/2):=by
      have A':‖A-T‖<m*‖T‖:=by simpa only [Metric.mem_ball,dist_eq_norm] using Aa
      rwa [nm] at A'
    have normLT:|(A-T) u|<r⁻¹*(δ/2):=by
      have h:‖(A-T) u‖≤‖A-T‖*‖u‖:=(A-T).le_opNorm u
      rw [norm,mul_one,Real.norm_eq_abs] at h
      exact h.trans_lt bound
    have low: r⁻¹*δ<T u := by
      change r⁻¹*δ < fderiv ℝ (t∘W x) 0 u
      rw [dT,ContinuousLinearMap.smul_apply,smul_eq_mul]
      exact mul_lt_mul_of_pos_left Au (inv_pos.mpr rp)
    have up:0<A u := by
      have e: (A-T) u = A u-T u :=rfl
      have h := (abs_lt.mp normLT).1
      rw [e] at h
      nlinarith [mul_pos (inv_pos.mpr rp) δp]
    have eq:A u=‖v‖⁻¹*A v:=by simp [u,smul_eq_mul]
    rw [eq] at up
    exact pos_of_mul_pos_right up (inv_pos.mpr nv).le
  · change ‖L‖≤C*‖T‖
    rw [nL,nT]
    dsimp [C]
    have h:‖b‖/‖a‖*‖a‖=‖b‖:=div_mul_cancel₀ _ nA.ne'
    calc
      _ = r⁻¹*((‖b‖/‖a‖)*‖a‖):=congrArg (fun q:ℝ=>r⁻¹*q) h.symm
      _ = (‖b‖/‖a‖)*(r⁻¹*‖a‖):=by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg (inv_pos.mpr rp).le nA.le)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_true_completed_normal_block_and_positive_side_physical_orientation_pay_the_same_log_clock_on_a_missing_corner
