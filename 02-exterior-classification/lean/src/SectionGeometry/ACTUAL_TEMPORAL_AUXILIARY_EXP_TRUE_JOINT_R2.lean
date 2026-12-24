import TOD6_HORIZON_GENERATOR_ACTUAL_CHART_IVP_SMOOTH_R2
import integration_tod3.StationaryActualGenericChartMetric

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
open GeodesicPath EMClassification.Tod3.StationaryRicci
noncomputable section

/-- The smoothing exponential uses the original auxiliary metric,
including when that metric is positive definite. Neither the native
spray nor its derivative is substituted by the Lorentz spray. -/
theorem actualS1_auxiliary_written_Exp_produces_original_smooth_IVP
    (g : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O) (q : SpaceTimeModel) (qO : q∈O)
    (GS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (det : ∀ x∈O,(g x).det≠0) :
    ∃ A : ActualChartIVP g O q,∀ v∈A.U,ContDiffAt ℝ ∞ A.sol v := by
  let p : GeodesicState := (q,0)
  let D := (Prod.fst : GeodesicState→SpaceTimeModel) ⁻¹' O
  have Do : IsOpen D := Oo.preimage continuous_fst
  obtain ⟨r,r0,B⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Do.mem_nhds (show p∈D from qO))
  let b : ContDiffBump p := ⟨r/2,r,half_pos r0,half_lt_self r0⟩
  let Γ := chartGamma g
  let F := geodesicField g
  let f := fun z : GeodesicState=>b z • F z
  have Fg : F=(fun z=>(z.2,-Γ z.1 z.2 z.2)) := by
    funext z
    exact Prod.ext rfl (chartGamma_geodesic g z.1 z.2)
  have Γs : ContDiffOn ℝ ∞ (fun z : GeodesicState=>Γ z.1) D :=
    (actual_chartGammaCLM_smooth g O Oo GS det).comp contDiff_fst.contDiffOn (fun _ Z=>Z)
  have FS : ContDiffOn ℝ ∞ F D := by
    rw [Fg]
    exact contDiff_snd.contDiffOn.prodMk
      (((Γs.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg)
  have fS : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases X : x∈D
    · exact b.contDiff.contDiffAt.smul (FS.contDiffAt (Do.mem_nhds X))
    · have h : x∉closedBall p r := fun hr=>X (B hr)
      apply (contDiffAt_const (c:=(0:GeodesicState))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem h] with y Y
      have hb : b.rOut≤dist y p := le_of_lt (lt_of_not_ge (fun h=>Y (mem_closedBall.mpr h)))
      change b y • F y=0
      rw [b.zero_of_le_dist hb,zero_smul]
  have feq (x : GeodesicState) (X : x∈closedBall p b.rIn) : f x=F x := by
    change b x • F x=F x
    rw [b.one_of_mem_closedBall X,one_smul]
  have f0 : f p=0 := (feq p (mem_closedBall_self b.rIn_pos.le)).trans (geodesicField_zero g q)
  obtain ⟨T,T0,U,Uo,PU,sol,R,Reg,V⟩ := actualGeodesicPhase_localSolve_fixedBox_smooth f fS p f0
  obtain ⟨W,Wo,pW,WU,H⟩ := actualFixedBox_stays_in_core p b.rIn b.rIn_pos sol R
    (Reg _ PU).continuousAt U Uo PU
  have N : ∀ᶠ z in 𝓝 p,z∈closedBall p b.rIn := closedBall_mem_nhds p b.rIn_pos
  have K : f=ᶠ[𝓝 p] F := N.mono feq
  let A : ActualChartIVP g O q :=
    ⟨T,T0,W,Wo,pW,f,fS.of_le (by simp),K,sol,R,
      (fun x X=>(Reg x (WU X)).of_le (by simp)),(fun x X=>V x (WU X)),
      (fun x X t=> B (closedBall_subset_closedBall b.rIn_lt_rOut.le (H x X t))),
      (fun x X t=>feq _ (H x X t))⟩
  exact ⟨A,fun x X=>Reg x (WU X)⟩

theorem actualS1_auxiliary_written_Exp_joint_inverse_is_smooth_at_diagonal
    {g : Cov2} {O : Set SpaceTimeModel} {q : SpaceTimeModel}
    (A : ActualChartIVP g O q) (H : ∀ v∈A.U,ContDiffAt ℝ ∞ A.sol v) :
    ∃ e : OpenPartialHomeomorph GeodesicState GeodesicState,
      (∀ v,e v=(v.1,A.exp v)) ∧ (q,0)∈e.source ∧ (q,q)∈e.target ∧
      ContDiffAt ℝ ∞ e.symm (q,q) := by
  have c := contDiffAt_fst.prodMk (A.actual_exp_contDiffAt_infty H A.domain_mem)
  have d := A.joint_deriv_rest
  let e := c.toOpenPartialHomeomorph A.joint d (by simp)
  refine ⟨e,fun _=>rfl,c.mem_toOpenPartialHomeomorph_source d (by simp),?_,?_⟩
  · rw [←A.joint_rest]
    exact c.image_mem_toOpenPartialHomeomorph_target d (by simp)
  · rw [←A.joint_rest]
    exact c.to_localInverse d (by simp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_written_Exp_produces_original_smooth_IVP
#print axioms EMClassification.Tod4.actualS1_auxiliary_written_Exp_joint_inverse_is_smooth_at_diagonal
