import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_C2_SAME_SOLUTION_R5

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The genuine local reflected solution is used on the same native
positive and negative half. A Lipschitz extension is made only to
invoke the global-domain auxiliary lemma. All its weak tests and
all actual chords are localized strictly inside the room of
agreement, so the returned C² jet is that of the original graph. -/
theorem c30rTod5_the_actual_local_reflected_maximal_weak_solution_keeps_its_own_jet_in_the_physical_convex_chamber_and_is_C2_on_a_smaller_true_room
    (u:SpaceModel→ℝ)(z:SpaceModel)(d e:ℝ)(dp:0<d)(ep:0<e)
    (L:NNReal)(lip:LipschitzOnWith L u (closedBall z d))
    (F:Ix3→ActualGraphFullJet→ℝ)(S:ActualGraphFullJet→ℝ)
    (K O:Set ActualGraphFullJet)(Kc:IsCompact K)(Kcv:Convex ℝ K)(Oo:IsOpen O)(KO:K⊆O)
    (jK:∀x∈closedBall z (d/2),actualGraphFullJetDisplay u x∈K)
    (fC:∀i,ContDiffOn ℝ ∞ (F i) O)(sC:ContDiffOn ℝ ∞ S O)
    (ell:∀a∈O,∀v:SpaceModel,e*‖v‖^2≤∑i:Ix3,
        (∑j:Ix3,fderiv ℝ (F i) a (0,0,endUnitAxis j)*v j)*v i)
    (sym:∀a∈O,∀i j,fderiv ℝ (F i) a (0,0,endUnitAxis j)=fderiv ℝ (F j) a (0,0,endUnitAxis i))
    (hF:∀i,IntegrableOn (fun x=>F i (actualGraphFullJetDisplay u x)) (closedBall z (d/2)) volume)
    (hS:IntegrableOn (fun x=>S (actualGraphFullJetDisplay u x)) (closedBall z (d/2)) volume)
    (weak:∀φ:SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z (d/2)→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (fun y=>S (actualGraphFullJetDisplay u y)) φ x)=0):
    ∃r>0,ContDiffOn ℝ 2 u (ball z r):=by
  obtain ⟨v,vL,agree⟩:=lip.extend_real
  have eg(x:SpaceModel)(hx:x∈ball z d):u=ᶠ[𝓝 x]v:=
    (isOpen_ball.eventually_mem hx).mono (fun y X=>agree (ball_subset_closedBall X))
  have dg(x:SpaceModel)(hx:x∈ball z d):
      actualGraphFullJetDisplay u x=actualGraphFullJetDisplay v x:=by
    unfold actualGraphFullJetDisplay
    rw [(eg x hx).self_of_nhds,(eg x hx).fderiv_eq]
  have small:closedBall z (d/2)⊆ball z d:=closedBall_subset_ball (half_lt_self dp)
  have jv(x:SpaceModel)(hx:x∈closedBall z (d/2)):actualGraphFullJetDisplay v x∈K:=by
    rw [←dg x (small hx)]
    exact jK x hx
  have Rf(i:Ix3):IntegrableOn (fun x=>F i (actualGraphFullJetDisplay v x)) (closedBall z (d/2)) volume:=
    (hF i).congr_fun_ae ((ae_restrict_mem measurableSet_closedBall).mono (fun x hx=>congrArg (F i) (dg x (small hx))))
  have Rs:IntegrableOn (fun x=>S (actualGraphFullJetDisplay v x)) (closedBall z (d/2)) volume:=
    hS.congr_fun_ae ((ae_restrict_mem measurableSet_closedBall).mono (fun x hx=>congrArg S (dg x (small hx))))
  have eq:∀φ:SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z (d/2)→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay v y))
        (fun y=>S (actualGraphFullJetDisplay v y)) φ x)=0:=by
    intro φ sm loc
    rw [←weak φ sm loc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases h:x∈ball z (d/2)
    · simp only [stationaryGraphWeakIntegrand,dg x ((ball_subset_ball (half_le_self dp.le)) h)]
    · have off:x∉tsupport φ:=fun hx=>h (loc hx)
      simp [stationaryGraphWeakIntegrand,fderiv_of_notMem_tsupport ℝ off,image_eq_zero_of_notMem_tsupport off]
  let R:=min (d/8) (1:ℝ)
  have Rp:0<R:=lt_min (by positivity) zero_lt_one
  have R1:R≤1:=min_le_right _ _
  have R3:3*R<d/2:=by have q:R≤d/8:=min_le_left _ _; linarith only [q,dp]
  have shift(k:Ix3)(h:ℝ)(hh:|h|<R)(x:SpaceModel)(hx:x∈closedBall z (2*R)):
      x+h • endUnitAxis k∈closedBall z (d/2):=by
    have E:dist (x+h • endUnitAxis k) x=|h|:=by
      rw [dist_eq_norm,show x+h • endUnitAxis k-x=h • endUnitAxis k by abel,
        norm_smul,Real.norm_eq_abs,endUnitAxis_basis,
        (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one,mul_one]
    apply mem_closedBall.mpr
    calc
      _≤dist (x+h • endUnitAxis k) x+dist x z:=dist_triangle _ _ _
      _≤R+2*R:=add_le_add (E.trans_le hh.le) (mem_closedBall.mp hx)
      _≤d/2:=by linarith only [R3]
  have seg(k:Ix3)(h:ℝ)(_h:0 < |h|)(hh:|h|<R):
      ∀ᵐ x ∂(volume:Measure SpaceModel),x∈closedBall z (2*R)→
        ∀t∈Icc (0:ℝ) 1,actualGraphOriginalChord v (endUnitAxis k) h x t∈K:=by
    filter_upwards with x
    intro hx t ht
    exact Kcv (jv x (closedBall_subset_closedBall (by linarith only [R3,Rp]) hx))
      (jv _ (shift k h hh x hx)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have fD (i:Ix3):∀a∈K,DifferentiableAt ℝ (F i) a:=fun a A=>
    ((fC i).contDiffAt (Oo.mem_nhds (KO A))).differentiableAt (by simp)
  have sD :∀a∈K,DifferentiableAt ℝ S a:=fun a A=>
    (sC.contDiffAt (Oo.mem_nhds (KO A))).differentiableAt (by simp)
  have fc (i:Ix3):ContinuousOn (fderiv ℝ (F i)) K:=((fC i).fderiv_of_isOpen Oo (m:=∞) (by simp)).continuousOn.mono KO
  have sc:ContinuousOn (fderiv ℝ S) K:=(sC.fderiv_of_isOpen Oo (m:=∞) (by simp)).continuousOn.mono KO
  have pos(a:ActualGraphFullJet)(A:a∈O)(q:Tangent)(q0:q≠0):
      0<spinPhysicalQuadratic (fun i j=>fderiv ℝ (F i) a (0,0,endUnitAxis j)) q:=by
    let a₀:SpaceModel:=WithLp.toLp 2 q
    have n0:a₀≠0:=fun p=>q0 (congrArg WithLp.ofLp p)
    apply (mul_pos ep (sq_pos_of_pos (norm_pos_iff.mpr n0))).trans_le
    refine (ell a A a₀).trans_eq ?_
    unfold spinPhysicalQuadratic
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change fderiv ℝ (F i) a (0,0,endUnitAxis j)*q j*q i=
      fderiv ℝ (F i) a (0,0,endUnitAxis j)*q i*q j
    ring
  obtain ⟨ρ,ρp,C₂⟩:=
    actualGraph_quasilinear_same_weak_solution_is_C2 F S v L vL z R (d/2) e Rp R1 R3 ep K Kc fD fc sD sc
      (fun a A=>ell a (KO A)) seg Rf Rs eq O Oo
      (fun i=>(fC i).of_le (by simp)) (sC.of_le (by simp)) (KO (jv z (mem_closedBall_self (half_pos dp).le))) sym pos
  let r:=min (d/2) ρ
  have rP:0<r:=lt_min (half_pos dp) ρp
  refine ⟨r,rP,(C₂.mono (ball_subset_ball (min_le_right _ _))).congr ?_⟩
  intro x hx
  exact agree (ball_subset_closedBall ((ball_subset_ball ((min_le_left _ _).trans (half_le_self dp.le))) hx))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_local_reflected_maximal_weak_solution_keeps_its_own_jet_in_the_physical_convex_chamber_and_is_C2_on_a_smaller_true_room
