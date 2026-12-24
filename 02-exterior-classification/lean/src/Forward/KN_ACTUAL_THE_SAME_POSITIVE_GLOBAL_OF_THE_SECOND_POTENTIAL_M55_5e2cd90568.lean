import TOD2_FORWARD_KN_ACTUAL_BOTH_LOCAL_MAXWELL_LAWS_FOLLOW_FROM_THE_SAME_RAW_GAUSS_WINDOW_WITH_NO_PRESCRIBED_GAP_NO_ANGULAR_GEOMETRY_AND_NO_END_M50

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_two_native_smooth_lapse_log_reads_and_the_same_constant_gap_recover_the_entire_coordinate_free_gradient_and_original_scalar_smoothness
    (S:Set SpaceModel) (op:IsOpen S) (p N:SpaceModel→ℝ) (d:ℝ)
    (plus:∀q∈S,0<p q+N q) (gap:∀q∈S,p q^2-N q^2=d^2):
    let u:=fun q=>Real.log (p q+N q)
    ContDiffOn ℝ ∞ N S → ContDiffOn ℝ ∞ u S →
    ContDiffOn ℝ ∞ p S ∧ ∀q∈S,∀v:SpaceModel,
      fderiv ℝ p q v=N q*fderiv ℝ u q v ∧ fderiv ℝ N q v=p q*fderiv ℝ u q v:=by
  intro u ns us
  have ps:ContDiffOn ℝ ∞ p S:=by
    apply (us.exp.sub ns).congr
    intro y hy
    change p y=Real.exp (Real.log (p y+N y))-N y
    rw [Real.exp_log (plus y hy)]
    ring
  refine ⟨ps,?_⟩
  intro q hq v
  have nd:DifferentiableAt ℝ N q:=(ns.contDiffAt (op.mem_nhds hq)).differentiableAt (by simp)
  have pd:DifferentiableAt ℝ p q:=(ps.contDiffAt (op.mem_nhds hq)).differentiableAt (by simp)
  have fixed:(fun y=>p y*p y-N y*N y)=ᶠ[𝓝 q](fun _=>d^2):=
    (op.eventually_mem hq).mono (fun y hy=>by simpa only [pow_two] using gap y hy)
  have j:=(pd.hasFDerivAt.mul pd.hasFDerivAt).sub (nd.hasFDerivAt.mul nd.hasFDerivAt)
  have zero:fderiv ℝ (fun y=>p y*p y-N y*N y) q=0:=fixed.fderiv_eq.trans (by simp)
  have row:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L v) (j.fderiv.symm.trans zero)
  change p q*fderiv ℝ p q v+p q*fderiv ℝ p q v-(N q*fderiv ℝ N q v+N q*fderiv ℝ N q v)=0 at row
  have eq:N q*fderiv ℝ N q v=p q*fderiv ℝ p q v:=by linarith only [row]
  have l:HasFDerivAt u ((p q+N q)⁻¹ • (fderiv ℝ p q+fderiv ℝ N q)) q:=(pd.hasFDerivAt.add nd.hasFDerivAt).log (plus q hq).ne'
  rw [l.fderiv]
  change fderiv ℝ p q v=N q*((p q+N q)⁻¹*(fderiv ℝ p q v+fderiv ℝ N q v)) ∧ fderiv ℝ N q v=p q*((p q+N q)⁻¹*(fderiv ℝ p q v+fderiv ℝ N q v))
  constructor <;> field_simp [(plus q hq).ne'] <;> linarith only [eq]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_native_smooth_lapse_log_reads_and_the_same_constant_gap_recover_the_entire_coordinate_free_gradient_and_original_scalar_smoothness
