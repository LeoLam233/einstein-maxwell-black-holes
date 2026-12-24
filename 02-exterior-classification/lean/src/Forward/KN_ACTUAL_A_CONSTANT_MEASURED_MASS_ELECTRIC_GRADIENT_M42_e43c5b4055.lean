import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ORIGINAL_ELECTRIC_AND_LAPSE_GRADIENTS_FIX_ONE_GLOBAL_NONNEGATIVE_MASS_GAP_THE_POSITIVE_BRANCH_AND_THE_ROUND_LOG_POTENTIAL_M39

/-! This is local and applies before choosing a radial chart. Once
the original invariant p²-N² is fixed, dp=N d log(p+N) in every
true horizontal direction. It no longer requires a separately
registered copy of the electric covector. -/
namespace EMClassification.Tod3.Recovery
open Filter Function Set
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000

theorem kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity
    (p N:SpaceModel→ℝ) (q:SpaceModel) (d:ℝ) (pd:DifferentiableAt ℝ p q) (nd:DifferentiableAt ℝ N q)
    (_np:0<N q) (plus:0<p q+N q) (const:∀ᶠ z in 𝓝 q,(p z)^2-(N z)^2=d^2):
    let u:=fun z=>Real.log (p z+N z)
    ∀v:SpaceModel,fderiv ℝ p q v=N q*fderiv ℝ u q v := by
  intro u
  let dp:=fderiv ℝ p q
  let dn:=fderiv ℝ N q
  have gap:HasFDerivAt (fun z=>(p z)^2-(N z)^2)
      ((p q • dp+p q • dp)-(N q • dn+N q • dn)) q:=by
    have hf:(fun z=>(p z)^2-(N z)^2)=(p*p-N*N):=by
      funext z
      change _=p z*p z-N z*N z
      rw [pow_two,pow_two]
    rw [hf]
    exact (pd.hasFDerivAt.mul pd.hasFDerivAt).sub (nd.hasFDerivAt.mul nd.hasFDerivAt)
  have zz:((p q • dp+p q • dp)-(N q • dn+N q • dn))=0:=
    gap.unique ((hasFDerivAt_const (𝕜:=ℝ) (d^2) q).congr_of_eventuallyEq const)
  have log:HasFDerivAt u ((p q+N q)⁻¹ • (dp+dn)) q:=(pd.hasFDerivAt.add nd.hasFDerivAt).log plus.ne'
  intro v
  have ev:=congrArg (fun k:SpaceModel→L[ℝ]ℝ=>k v) zz
  change (p q*dp v+p q*dp v)-(N q*dn v+N q*dn v)=0 at ev
  have e:p q*dp v=N q*dn v:=by linarith only [ev]
  rw [log.fderiv]
  change dp v=N q*((p q+N q)⁻¹*(dp v+dn v))
  field_simp [plus.ne']
  linarith only [e]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_positive_electric_mass_gap_already_determines_dp_on_every_horizontal_original_velocity
