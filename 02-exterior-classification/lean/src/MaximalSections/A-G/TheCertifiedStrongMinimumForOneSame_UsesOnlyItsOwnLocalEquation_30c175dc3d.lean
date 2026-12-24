import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NATIVE_WEAK_JACOBI_R2
import TOD6_HORIZON_ACTUAL_WEAK_STRONG_MINIMUM_R2
import TOD6_HORIZON_FINITE_FAMILY_COMPACT_BOUND

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Specialization of the verified local strong minimum principle to one
smooth homogeneous divergence equation with its actual first order flux.
The Lipschitz test representation is produced from that same equation. -/
theorem c30rTod5_a_nonnegative_smooth_local_divergence_solution_reaching_zero_vanishes_on_an_open_smaller_ball
    (A:SpaceModel→Fin 3→Fin 3→ℝ)(b:SpaceModel→Fin 3→ℝ)
    (u:SpaceModel→ℝ)(R c:ℝ)(Rp:0<R)(cp:0<c)
    (aS:∀i j,ContDiffOn ℝ ∞ (fun x=>A x i j) (ball (0:SpaceModel) R))
    (bS:∀i,ContDiffOn ℝ ∞ (fun x=>b x i) (ball (0:SpaceModel) R))
    (uS:ContDiffOn ℝ ∞ u (ball (0:SpaceModel) R))
    (up:∀x∈ball (0:SpaceModel) R,0≤u x)(u0:u 0=0)
    (ell:∀x∈ball (0:SpaceModel) R,∀ v:SpaceModel,c*‖v‖^2≤
       ∑i:Fin 3,(∑j:Fin 3,A x i j*v j)*v i)
    (pde:∀ x∈ball (0:SpaceModel) R,(∑i:Fin 3,
      fderiv ℝ (fun y=>(∑j:Fin 3,A y i j*fderiv ℝ u y (horizonWrittenBasis j))+b y i*u y) x
        (horizonWrittenBasis i))=0):
    ∃r>0,EqOn u 0 (ball (0:SpaceModel) r) := by
  classical
  let d:=min (R/8) (1/2)
  have dp:0<d:=lt_min (by positivity) (by norm_num)
  have d₁:d≤1:=(min_le_right _ _).trans (by norm_num)
  have dR:d≤R/8:=min_le_left _ _
  have d2:2*d<R:=by linarith only [dR,Rp]
  let s:ℝ:=(2*d+R)/2
  have ds:2*d<s:=by dsimp [s];linarith only [d2]
  have sp:0<s:=(by positivity : 0<2*d).trans ds
  have sr:s<R:=by dsimp [s];linarith only [d2]
  let U:=ball (0:SpaceModel) R
  let K:=closedBall (0:SpaceModel) (2*d)
  let μ:Measure SpaceModel:=volume.restrict K
  have KU:K⊆U:=closedBall_subset_ball d2
  have kc:IsCompact K:=isCompact_closedBall _ _
  let F(i:Fin 3)(x:SpaceModel):ℝ:=(∑j:Fin 3,A x i j*fderiv ℝ u x (horizonWrittenBasis j))+b x i*u x
  have Fs(i:Fin 3):ContDiffOn ℝ ∞ (F i) U:=
    (ContDiffOn.sum fun j _=>(aS i j).mul
      ((uS.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const)).add ((bS i).mul uS)
  obtain ⟨F',L',v,hF',hL',hv,hvK,hv0,germ⟩ :=
    actualContact_local_flux_family (2*d) s R ds sp sr F (fun _=>0) u Fs contDiffOn_const uS up
  choose C CF using fun i=>graphActual_compactSmooth_global_lipschitz
    (F' i) ((hF' i).1.of_le (by simp)) (hF' i).2
  obtain ⟨Cv,V⟩ := graphActual_compactSmooth_global_lipschitz v (hv.of_le (by simp)) hvK
  obtain ⟨B,Bv⟩ := (show IsCompact (tsupport v) from hvK).exists_bound_of_continuousOn hv.continuous.continuousOn
  have hV (x:SpaceModel):v x∈Icc 0 (max 0 B):=by
    refine ⟨hv0 x,?_⟩
    by_cases X:x∈tsupport v
    · exact (le_abs_self (v x)).trans ((by simpa only [Real.norm_eq_abs] using Bv x X : |v x|≤B).trans
        (le_max_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport X]
      exact le_max_left _ _
  have fluxZero (x:SpaceModel)(X:x∈K):
      (∑i:Fin 3,fderiv ℝ (F' i) x (horizonWrittenBasis i))≤L' x:=by
    rw [(germ x X).2.1.eq_of_nhds]
    have E (i : Fin 3) : fderiv ℝ (F' i) x=fderiv ℝ (F i) x := ((germ x X).1 i).fderiv_eq
    simp_rw [E]
    exact (pde x (KU X)).le
  have Acont(i j:Fin 3):ContinuousOn (fun x=>A x i j) K:=(aS i j).continuousOn.mono KU
  have bcont(i:Fin 3):ContinuousOn (fun x=>b x i) K:=(bS i).continuousOn.mono KU
  obtain ⟨M,Mn,MA⟩:=horizon_finite_family_uniform_bound_on_compact
    (fun ij:Fin 3×Fin 3=>fun x=>A x ij.1 ij.2) kc (fun ij=>Acont ij.1 ij.2)
  obtain ⟨J,Jn,Jb⟩:=horizon_finite_family_uniform_bound_on_compact (fun i:Fin 3=>fun x=>b x i) kc bcont
  have Aae(i j:Fin 3):AEStronglyMeasurable (fun x=>A x i j) μ:=
    (Acont i j).aestronglyMeasurable isClosed_closedBall.measurableSet
  have bae(i:Fin 3):AEStronglyMeasurable (fun x=>b x i) μ:=
    (bcont i).aestronglyMeasurable isClosed_closedBall.measurableSet
  have AK:∀ᵐ x ∂μ,x∈K:=ae_restrict_mem measurableSet_closedBall
  have v0:v 0=0:=((germ 0 (mem_closedBall_self (by positivity))).2.2.eq_of_nhds).trans u0
  have h:=horizon_actual_nonnegative_weak_zero_on_smaller_ball A b (fun _ _=>0) (fun _=>0) v V hV v0
    dp d₁ cp Mn Jn (le_refl (0:ℝ)) (le_refl (0:ℝ))
    Aae bae (fun _=>aestronglyMeasurable_const) aestronglyMeasurable_const
    (AK.mono fun x X i j=>by simpa only [Real.norm_eq_abs] using MA (i,j) x X)
    (AK.mono fun x X i=>by simpa only [Real.norm_eq_abs] using Jb i x X)
    (Eventually.of_forall (fun _ _=>by rw [abs_zero]))
    (Eventually.of_forall (fun _=>by rw [abs_zero]))
    (AK.mono fun x X=>ell x (KU X))
    (by
      intro f D fLip f₀ supp
      have H:=actualHorizontal_contact_rough_weak_divergence (fun x i=>F' i x) L' f horizonWrittenBasis
        K K kc Subset.rfl C D CF (fun i=>(hF' i).2)
        (fun i=>(hF' i).1.of_le (by simp)) hL'.continuous fLip supp f₀ fluxZero
      refine H.trans_eq ?_
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by
        by_cases X:x∈K
        · have vv:=((germ x X).2.2).eq_of_nhds
          have dv:=((germ x X).2.2).fderiv_eq (𝕜:=ℝ)
          have E(i:Fin 3):F' i x=(∑j:Fin 3,A x i j*fderiv ℝ v x (horizonWrittenBasis j))+b x i*v x:=by
            rw [((germ x X).1 i).eq_of_nhds,vv,dv]
          simp only [E,(germ x X).2.1.eq_of_nhds,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
        · have no:x∉tsupport f:=fun F=>X (supp F)
          simp only [image_eq_zero_of_notMem_tsupport no,fderiv_of_notMem_tsupport ℝ no,
            zero_apply,mul_zero,Finset.sum_const_zero,add_zero]))
  refine ⟨d/4,by positivity,?_⟩
  intro x X
  have xK:x∈K:=closedBall_subset_closedBall (show d/4≤2*d by linarith only [dp]) (ball_subset_closedBall X)
  exact (germ x xK).2.2.eq_of_nhds.symm.trans (h X)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_nonnegative_smooth_local_divergence_solution_reaching_zero_vanishes_on_an_open_smaller_ball
