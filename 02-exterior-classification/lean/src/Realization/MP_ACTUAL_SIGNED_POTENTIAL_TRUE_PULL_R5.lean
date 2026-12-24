import TOD2_REALIZATION_MP_ACTUAL_NORMALIZED_SPHERE_LINE
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_WHOLE_METRIC_PULL_R4

/-! The exterior Coulomb potential and the signed angularly
rescaled one-form are differentiated on the same normalized
sphere germ. Thus the (r H_0^2) apparent singularity cancels
inside the actual signed two-form, not a replacement layout. -/
namespace EMClassification.MPCenters
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {k:ℕ}
local notation "V" => KNConverse.KNModelVelocity

theorem mp_actual_signed_potential_value_reads_original_Hinv
    (P:MPCenters k) (i:Fin k) (r:ℝ) (n:Spatial) (rp:0<r)
    (N:spatialDot n n=1) (S:∀j,P.actualMPBlowupPosition i r n≠P.center j) :
    P.mpSignedActualPotentialScalar i (r,n)=(P.H ⟨P.actualMPBlowupPosition i r n,S⟩)⁻¹ := by
  let y:P.Exterior:=⟨P.actualMPBlowupPosition i r n,S⟩
  let h:=P.H y
  have h0 : 0<h := zero_lt_one.trans_le (norm_mp_actual_harmonic_margin P y).1
  have e := P.actualMP_harmonic_factor_exact_blowup i r n rp N S
  change h=P.mass i/r+P.actualMPRegularBase i+r*P.actualMPRegularSignedFactor i r n at e
  have d : P.mpSignedCollarDenominator i (r,n)=r*h := by
    unfold mpSignedCollarDenominator mpCollarRegular
    dsimp only
    rw [e]
    field_simp [rp.ne']
  change r/P.mpSignedCollarDenominator i (r,n)=h⁻¹
  rw [d]
  field_simp [rp.ne',h0.ne']

theorem mp_actual_native_ambient_H_full_differential_in_any_direction (P:MPCenters k)
    (y:P.Exterior) (u:Spatial) : fderiv ℝ P.actualMPAmbientH y.val u=P.dH y u := by
  have D := (P.actualMP_native_exterior_smooth_field_and_axis_gradient y).1.differentiableAt (by simp)
  have Q : HasDerivAt (fun t:ℝ=>y.val+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add y.val
  have H := D.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) Q (by simp)
  exact H.unique (P.actualMPAmbientH_true_line_first y u)

theorem mp_actual_signed_potential_true_pull_on_normalized_sphere_germ
    (P:MPCenters k) (i:Fin k) (r:ℝ) (n w:Spatial) (v:ℝ)
    (rp:0<r) (N:spatialDot n n=1) (T:spatialDot n w=0)
    (S:∀j,P.actualMPBlowupPosition i r n≠P.center j)
    (A:P.mpSignedCollarDenominator i (r,n)≠0) :
    let y:P.Exterior:=⟨P.actualMPBlowupPosition i r n,S⟩
    fderiv ℝ (P.mpSignedActualPotentialScalar i) (r,n) (v,w)=
      -((P.H y)^2)⁻¹*P.dH y (v • n+r • w) := by
  intro y
  let ρ:=fun t:ℝ=>r+t*v
  let ν:=mpActualRenormalizedSphereLine n w
  let z:=fun t:ℝ=>(ρ t,ν t)
  let b:=fun t:ℝ=>P.actualMPBlowupPosition i (ρ t) (ν t)
  let d:=v • n+r • w
  have RD : HasDerivAt ρ v 0 := by
    simpa [ρ] using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add r
  have R0 : ρ 0=r:=by simp [ρ]
  have ⟨N0,ND,NU⟩:=mp_actual_sphere_line_has_true_screen_velocity_and_unit_germ n w N T
  have ZD : HasDerivAt z (v,w) 0 := RD.prodMk ND
  have Z0 : z 0=(r,n):=Prod.ext R0 N0
  have BD : HasDerivAt b d 0 := by
    apply ((RD.smul ND).const_add (P.center i)).congr_deriv
    change ρ 0 • w+v • ν 0=d
    rw [show ν 0=n from N0,R0]
    exact add_comm _ _
  have B0 : b 0=y.val :=
    congrArg (fun y:ℝ×Spatial=>P.actualMPBlowupPosition i y.1 y.2) Z0
  have far (j:Fin k) : ∀ᶠ t in 𝓝 (0:ℝ),b t≠P.center j :=
    BD.continuousAt.eventually_ne (B0.symm ▸ S j)
  have farAll : ∀ᶠ t in 𝓝 (0:ℝ),∀ j:Fin k,b t≠P.center j := by
    exact Filter.eventually_all.mpr far
  have rpos : ∀ᶠ t in 𝓝 (0:ℝ),0<ρ t := RD.continuousAt.eventually (Ioi_mem_nhds (R0.symm ▸ rp))
  have same : (P.mpSignedActualPotentialScalar i∘z)=ᶠ[𝓝 0] (fun t=>(P.actualMPAmbientH (b t))⁻¹) := by
    filter_upwards [rpos,NU,farAll] with t rT nT sT
    have h := P.mp_actual_signed_potential_value_reads_original_Hinv i (ρ t) (ν t) rT nT sT
    change P.mpSignedActualPotentialScalar i (z t)=(P.actualMPAmbientH (b t))⁻¹
    exact h.trans (congrArg Inv.inv (P.actualMPAmbientH_is_original_H ⟨b t,sT⟩).symm)
  have H : DifferentiableAt ℝ P.actualMPAmbientH y.val :=
    (P.actualMP_native_exterior_smooth_field_and_axis_gradient y).1.differentiableAt (by simp)
  have hD := H.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) BD B0.symm
  rw [P.mp_actual_native_ambient_H_full_differential_in_any_direction] at hD
  have h0 : P.actualMPAmbientH (b 0)≠0 := (P.actualMPAmbientH_pos _).ne'
  have K := ((hD.inv h0).congr_of_eventuallyEq same)
  have aa : ContDiffAt ℝ ∞ (P.mpSignedCollarDenominator i) (r,n) := by
    have B := P.actualMPRegularSignedFactor_contDiffAt i (r,n) (fun j _=>S j)
    unfold mpSignedCollarDenominator mpCollarRegular
    exact (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).add ((contDiffAt_fst.pow 2).mul B)
  have Q : DifferentiableAt ℝ (P.mpSignedActualPotentialScalar i) (r,n) :=
    (contDiffAt_fst.div aa A : ContDiffAt ℝ ∞ (P.mpSignedActualPotentialScalar i) (r,n)).differentiableAt (by simp)
  have qD := Q.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ZD Z0.symm
  have E := qD.unique K
  change fderiv ℝ (P.mpSignedActualPotentialScalar i) (r,n) (v,w)=-(P.dH y d)/(P.actualMPAmbientH (b 0))^2 at E
  rw [B0,P.actualMPAmbientH_is_original_H] at E
  rw [E,div_eq_mul_inv]
  ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_potential_value_reads_original_Hinv
#print axioms EMClassification.MPCenters.mp_actual_native_ambient_H_full_differential_in_any_direction
#print axioms EMClassification.MPCenters.mp_actual_signed_potential_true_pull_on_normalized_sphere_germ
