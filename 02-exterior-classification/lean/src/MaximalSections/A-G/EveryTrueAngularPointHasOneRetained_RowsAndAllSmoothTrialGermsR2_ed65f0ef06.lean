import C30RTod5EveryActualOpenAngularRoomHasOneInnerBallAndOneCompactCutoffExtendingAllItsPhysicalSmoothCoefficientsR3
import C30RTod5OneGenuineCompactAngularRoomPaysItsEllipticityAndWeightedCutoffEnergyFromItsOwnPositiveScreen

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

private theorem generalizedCompactDualAngularEllipticity
    {X:Type*}[TopologicalSpace X](K:Set X)(Kc:IsCompact K)(Kn:K.Nonempty)
    (a b c:X→ℝ)(ac:ContinuousOn a K)(bc:ContinuousOn b K)(cc:ContinuousOn c K)
    (pos:∀x∈K,∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair (a x) (b x) (c x) v v) :
    ∃ l>0,∀x∈K,∀v:Ω,l*(v.1^2+v.2^2)≤c30rTod5ActualScreenDualPair (a x) (b x) (c x) v v := by
  classical
  let J:Set Ω:={v|v.1^2+v.2^2=1}
  have Jm:IsClosed J:=isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have inBox:J⊆Icc (-1:ℝ) 1×ˢIcc (-1:ℝ) 1:=by
    intro v hv
    change v.1^2+v.2^2=1 at hv
    have h₁:|v.1|≤1:=by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      nlinarith only [hv,sq_nonneg v.2]
    have h₂:|v.2|≤1:=by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      nlinarith only [hv,sq_nonneg v.1]
    exact ⟨abs_le.mp h₁,abs_le.mp h₂⟩
  have Jc:IsCompact J:=(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset Jm inBox
  have Jn:J.Nonempty:=⟨(1,0),by norm_num [J]⟩
  let f(z:X×Ω):=c30rTod5ActualScreenDualPair (a z.1) (b z.1) (c z.1) z.2 z.2
  have af:ContinuousOn (fun z:X×Ω=>a z.1) (K×ˢJ):=
    ac.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have bf:ContinuousOn (fun z:X×Ω=>b z.1) (K×ˢJ):=
    bc.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have cf:ContinuousOn (fun z:X×Ω=>c z.1) (K×ˢJ):=
    cc.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have x:ContinuousOn (fun z:X×Ω=>z.2.1) (K×ˢJ):=(continuous_fst.comp continuous_snd).continuousOn
  have y:ContinuousOn (fun z:X×Ω=>z.2.2) (K×ˢJ):=(continuous_snd.comp continuous_snd).continuousOn
  have fo:ContinuousOn f (K×ˢJ):=
    (((af.mul x).mul x).add (bf.mul ((x.mul y).add (y.mul x)))).add ((cf.mul y).mul y)
  obtain ⟨z,zz,mm⟩:=(Kc.prod Jc).exists_isMinOn (Kn.prod Jn) fo
  have zn:z.2≠0:=by
    intro h
    have t:z.2.1^2+z.2.2^2=1:=zz.2
    simp [h] at t
  refine ⟨f z,pos z.1 zz.1 z.2 zn,?_⟩
  intro x hx v
  by_cases vz:v=0
  · simp [vz,c30rTod5ActualScreenDualPair]
  · have qp:0<v.1^2+v.2^2:=by
      by_cases hv:v.1=0
      · have h₂:v.2≠0:=fun h=>vz (Prod.ext hv h)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)
    let n:=Real.sqrt (v.1^2+v.2^2)
    have np:0<n:=Real.sqrt_pos.2 qp
    have ns:n^2=v.1^2+v.2^2:=Real.sq_sqrt qp.le
    let w:Ω:=(v.1/n,v.2/n)
    have memJ:w∈J:=by
      change (v.1/n)^2+(v.2/n)^2=1
      rw [div_pow,div_pow,←add_div,ns,div_self qp.ne']
    have low:f z≤f (x,w):=mm ⟨hx,memJ⟩
    have same:f (x,v)=n^2*f (x,w):=by
      dsimp only [f,w,c30rTod5ActualScreenDualPair]
      field_simp [np.ne'] <;> ring
    change f z*(v.1^2+v.2^2)≤f (x,v)
    rw [←ns,same,mul_comm (f z)]
    exact mul_le_mul_of_nonneg_left low (sq_nonneg n)

/-- Every point of the actual written angular room has a smaller ball on
which the original weighted operator is unchanged. The same bump makes
all rows and every actual local smooth scalar globally smooth for the
compact Euclidean test identity, but no ellipticity is asserted outside
that retained ball. -/
theorem c30rTod5_every_point_of_the_true_angular_operator_has_a_retained_uniformly_elliptic_ball_and_the_same_original_rows
    {E₂:Type*}[NormedAddCommGroup E₂][NormedSpace ℝ E₂][FiniteDimensional ℝ E₂]
    (U:Set E₂)(Uo:IsOpen U)(z:E₂)(Zu:z∈U)
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)
    (as:∀i j,ContDiffOn ℝ ∞ (a i j) U)(bs:∀i,ContDiffOn ℝ ∞ (b i) U)
    (sym:∀x∈U,∀i j,a i j x=a j i x)
    (pos:∀x∈U,∀v:Fin 2→ℝ,v≠0→0<∑i,∑j,a i j x*v i*v j):
    ∃ O:Opens E₂,z∈O ∧ (O:Set E₂)⊆U ∧
      ∃ (P:Fin 2→Fin 2→E₂→ℝ)(Q:Fin 2→E₂→ℝ)(c:ℝ),
        (∀i j,ContDiff ℝ ∞ (P i j)) ∧ (∀i,ContDiff ℝ ∞ (Q i)) ∧
        (∀x∈O,∀i j,P i j x=a i j x) ∧ (∀x∈O,∀i,Q i x=b i x) ∧
        (∀x∈O,∀i j,P i j x=P j i x) ∧
        0<c ∧ c≤1 ∧
        (∀x∈O,∀v:Fin 2→ℝ,c*(∑i,v i^2)≤∑i,∑j,P i j x*v i*v j) ∧
        ∀f:E₂→ℝ,ContDiffOn ℝ ∞ f U→∃g:E₂→ℝ,ContDiff ℝ ∞ g ∧ EqOn g f O := by
  classical
  obtain ⟨r,rp,β,βs,βc,kU,βU,βone,get⟩:=
    c30rTod5_one_actual_angular_room_has_a_single_compact_cutoff_extending_all_local_smooth_scalars_without_changing_the_inner_ball U Uo z Zu
  let K:=Metric.closedBall z r
  let O:Opens E₂:=⟨Metric.ball z r,Metric.isOpen_ball⟩
  have zO:z∈O:=Metric.mem_ball_self rp
  have OK:(O:Set E₂)⊆K:=Metric.ball_subset_closedBall
  have OU:(O:Set E₂)⊆U:=OK.trans kU
  let P:=fun i j x=>β x*a i j x
  let Q:=fun i x=>β x*b i x
  have Ps(i j:Fin 2):ContDiff ℝ ∞ (P i j):=(get _ (as i j)).1
  have Qs(i:Fin 2):ContDiff ℝ ∞ (Q i):=(get _ (bs i)).1
  have Pr(x:E₂)(X:x∈O)(i j:Fin 2):P i j x=a i j x:=(get _ (as i j)).2.2 (OK X)
  have Qr(x:E₂)(X:x∈O)(i:Fin 2):Q i x=b i x:=(get _ (bs i)).2.2 (OK X)
  have Quad(x:E₂)(X:x∈U)(v:Fin 2→ℝ):
      (∑i,∑j,a i j x*v i*v j)=c30rTod5ActualScreenDualPair (a 0 0 x) (a 0 1 x) (a 1 1 x) (v 0,v 1) (v 0,v 1):=by
    simp only [Fin.sum_univ_two,c30rTod5ActualScreenDualPair,sym x X 1 0]
    ring
  have p'(x:E₂)(X:x∈K)(w:Ω)(wn:w≠0):
      0<c30rTod5ActualScreenDualPair (a 0 0 x) (a 0 1 x) (a 1 1 x) w w:=by
    let v:Fin 2→ℝ:=fun i=>if i=0 then w.1 else w.2
    have t:v 0=w.1:=rfl
    have t':v 1=w.2:=rfl
    have vn:v≠0:=by
      intro h
      apply wn
      exact Prod.ext (t.symm.trans (congrFun h 0)) (t'.symm.trans (congrFun h 1))
    exact (Quad x (kU X) v ▸ pos x (kU X) v vn)
  obtain ⟨l,lp,ell⟩:=generalizedCompactDualAngularEllipticity
    K (isCompact_closedBall _ _) ⟨z,Metric.mem_closedBall_self rp.le⟩
    (a 0 0) (a 0 1) (a 1 1) ((as 0 0).continuousOn.mono kU) ((as 0 1).continuousOn.mono kU) ((as 1 1).continuousOn.mono kU) p'
  let c:=min l 1
  refine ⟨O,zO,OU,P,Q,c,Ps,Qs,Pr,Qr,
    fun x X i j=> (Pr x X i j).trans ((sym x (OU X) i j).trans (Pr x X j i).symm),
    lt_min lp zero_lt_one,min_le_right _ _,?_,?_⟩
  · intro x X v
    simp_rw [Pr x X]
    rw [Quad x (OU X) v,Fin.sum_univ_two]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
    exact ell x (OK X) (v 0,v 1)
  · intro f fs
    exact ⟨fun x=>β x*f x,(get f fs).1,(get f fs).2.2.mono OK⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_point_of_the_true_angular_operator_has_a_retained_uniformly_elliptic_ball_and_the_same_original_rows