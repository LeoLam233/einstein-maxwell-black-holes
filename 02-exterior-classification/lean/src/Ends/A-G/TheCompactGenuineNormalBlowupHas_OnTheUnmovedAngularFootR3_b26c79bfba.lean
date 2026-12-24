import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.ChartCovariance
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Z" => (ℝ × ((ℝ × E) × E))
local notation "A4" => (Matrix Ix4 Ix4 ℝ)

def originalNormalBlowupMetricJet (f:Z→A4) (p:Z):ActualNativeMetricJet:=
 (f p,fun i=>fderiv ℝ (fun z:E=>f (p.1,p.2.1,z)) p.2.2 (eAxis i))

private theorem smoothJet (f:Z→A4) (p:Z) (sm:ContDiffAt ℝ ∞ f p):
 ContDiffAt ℝ ∞ (originalNormalBlowupMetricJet f) p:=by
 let take (i j:Ix4):A4→L[ℝ]ℝ:=(show (Ix4→ℝ)→L[ℝ]ℝ from ContinuousLinearMap.proj j).comp
      (show A4→L[ℝ](Ix4→ℝ) from ContinuousLinearMap.proj i)
 let m:=fun v:Z×E=>(v.1.1,v.1.2.1,v.2)
 have mc:ContDiff ℝ ∞ m:=by dsimp only [m];fun_prop
 have visit:ContDiffAt ℝ ∞ (fun q:Z=>q.2.2) p:=by fun_prop
 refine sm.prodMk (contDiffAt_pi.mpr (fun k=>contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>?_))))
 let b:=fun (q:Z)(z:E)=>f (q.1,q.2.1,z)
 let h:=take i j
 have u:ContDiffAt ℝ ∞ (Function.uncurry (fun q=>h∘b q)) (p,p.2.2):=
   h.contDiff.contDiffAt.comp _ (sm.comp (p,p.2.2) mc.contDiffAt)
 have hs:= (u.fderiv (m:=∞) (g:=fun q:Z=>q.2.2) visit (by simp)).clm_apply (contDiffAt_const (c:=eAxis k))
 apply hs.congr_of_eventuallyEq
 have a:ContDiffAt ℝ 1 f p:=sm.of_le (by simp)
 filter_upwards [a.eventually (by simp)] with q hq
 have ins:ContDiffAt ℝ 1 (b q) q.2.2:=hq.comp q.2.2 (show ContDiffAt ℝ 1 (fun w:E=>(q.1,q.2.1,w)) q.2.2 by fun_prop)
 have eq:= (h.hasFDerivAt.comp q.2.2 ins.differentiableAt_one.hasFDerivAt).fderiv
 exact (congrArg (fun L:E→L[ℝ]ℝ=>L (eAxis k)) eq).symm
/-- Compactness is required only in the true parameter, foot and rescaled
room. The zero-scale identities are identities of the physical spatial germs,
including the moving angular directions, not just of their values. -/
theorem a_jointly_smooth_actual_normal_blowup_and_its_model_with_the_same_angular_foot_have_a_uniform_linear_error_in_the_full_rescaled_metric_first_jet
    (K:Set ((ℝ×E)×E))(kc:IsCompact K)(g h:Z→A4)
    (sm:∀p∈K,ContDiffAt ℝ ∞ g (0,p) ∧ ContDiffAt ℝ ∞ h (0,p))
    (foot:∀p∈K,(fun z:E=>g (0,p.1,z))=ᶠ[𝓝 p.2](fun z:E=>h (0,p.1,z))):
    ∃η>0,∃C≥0,∀ε∈Icc (0:ℝ) η,∀p∈K,
      ‖originalNormalBlowupMetricJet g (ε,p)-originalNormalBlowupMetricJet h (ε,p)‖≤C*ε:=by
  let J:=fun z:Z=>originalNormalBlowupMetricJet g z-originalNormalBlowupMetricJet h z
  let O: Set Z:={z|ContDiffAt ℝ 1 J z}
  have oo:IsOpen O:=isOpen_iff_mem_nhds.mpr (fun z (hz:ContDiffAt ℝ 1 J z)=>hz.eventually (by simp))
  have jc:ContDiffOn ℝ 1 J O:=fun z hz=>(show ContDiffAt ℝ 1 J z from hz).contDiffWithinAt
  let K₀:Set Z:=({0}:Set ℝ)×ˢK
  have cc:IsCompact K₀:=isCompact_singleton.prod kc
  have inside:K₀⊆O:=by
    rintro ⟨a,p⟩ ⟨ha,hp⟩
    have az:a=0:=ha
    subst a
    change ContDiffAt ℝ 1 J (0,p)
    exact ((smoothJet g (0,p) (sm p hp).1).sub (smoothJet h (0,p) (sm p hp).2)).of_le (by simp)
  obtain ⟨η,ep,inc⟩:=cc.exists_cthickening_subset_open oo inside
  have tc:IsCompact (cthickening η K₀):=cc.cthickening
  obtain ⟨B,bd⟩:=tc.exists_bound_of_continuousOn ((jc.continuousOn_fderiv_of_isOpen oo (by norm_num)).mono inc)
  refine ⟨η,ep,max 0 B,le_max_left _ _,?_⟩
  intro ε he p hp
  let x:Z:=(0,p)
  let y:Z:=(ε,p)
  have hx:x∈K₀:=⟨rfl,hp⟩
  have distxy:‖y-x‖=ε:=by simp [y,x,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg he.1,he.1]
  have yb:y∈closedBall x η:=by rw [mem_closedBall,dist_eq_norm,distxy];exact he.2
  have xb:x∈closedBall x η:=mem_closedBall_self ep.le
  have cb:closedBall x η⊆cthickening η K₀:=fun w hw=>mem_cthickening_of_dist_le w x η K₀ hx hw
  have j0:J x=0:=by
    have z:originalNormalBlowupMetricJet g x=originalNormalBlowupMetricJet h x:=by
      apply Prod.ext
      · exact (foot p hp).self_of_nhds
      · funext i
        exact congrArg (fun T:E→L[ℝ]A4=>T (eAxis i)) (foot p hp).fderiv_eq
    exact sub_eq_zero.mpr z
  have d(z:Z)(hz:z∈closedBall x η):DifferentiableAt ℝ J z:=(jc.contDiffAt (oo.mem_nhds (inc (cb hz)))).differentiableAt_one
  have out:=(convex_closedBall x η).norm_image_sub_le_of_norm_fderiv_le d
    (fun z hz=>(bd z (cb hz)).trans (le_max_right 0 B)) xb yb
  rw [j0,sub_zero,distxy] at out
  exact out

#print axioms a_jointly_smooth_actual_normal_blowup_and_its_model_with_the_same_angular_foot_have_a_uniform_linear_error_in_the_full_rescaled_metric_first_jet
end
end EMClassification.C30RSeatEnds
