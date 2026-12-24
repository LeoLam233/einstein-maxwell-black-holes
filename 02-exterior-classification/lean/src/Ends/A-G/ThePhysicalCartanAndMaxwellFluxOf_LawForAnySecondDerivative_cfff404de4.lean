import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => ℝ×ℝ
local notation "V₁" => (Y→L[ℝ]ℝ)
local notation "V₂" => (Y→L[ℝ]Y→L[ℝ]ℝ)

/-- The actual angular vorticity, not a coordinate Christoffel tensor. -/
def originalMaterialAngularVorticity (a:Y→V₁)(x p q:Y):ℝ:=
  fderiv ℝ a x p q-fderiv ℝ a x q p

theorem pulling_back_the_true_angular_drift_covector_transports_its_material_vorticity_in_every_real_room
 (Φ:Y→Y)(x:Y)(smooth:ContDiffAt ℝ ∞ Φ x)(a b:Y→V₁)(db:DifferentiableAt ℝ b (Φ x))
 (agree:a=ᶠ[𝓝 x] (fun y=>(b (Φ y)).comp (fderiv ℝ Φ y)))(p q:Y):
 originalMaterialAngularVorticity a x p q=
  originalMaterialAngularVorticity b (Φ x) (fderiv ℝ Φ x p) (fderiv ℝ Φ x q):=by
 let J:=fderiv ℝ (fderiv ℝ Φ) x
 let L:=fderiv ℝ Φ x
 have dB:HasFDerivAt (fun z=>b (Φ z)) ((fderiv ℝ b (Φ x)).comp L) x:=
   db.hasFDerivAt.comp x (smooth.differentiableAt (by simp)).hasFDerivAt
 have dL:HasFDerivAt (fderiv ℝ Φ) J x:=
   ((smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
 have dA:=(dB.clm_comp dL).congr_of_eventuallyEq agree
 have val(u v:Y):fderiv ℝ a x u v=
    b (Φ x) (J u v)+fderiv ℝ b (Φ x) (L u) (L v):=by rw [dA.fderiv];rfl
 have sym:J p q=J q p:=smooth.isSymmSndFDerivAt (by simp) p q
 unfold originalMaterialAngularVorticity
 rw [val p q,val q p,sym]
 ring

/-- Twice the physical current with its first index lowered.  Its last term
is the old Faraday area itself contracted into the physical drift. -/
def originalMaterialIntrinsicChargedFluxCovector
 (Γ h₀ ψ ell:Y→ℝ)(W h:Y→V₁)(F:Y→V₂)(v:Y→Y)(x q:Y):ℝ:=
 fderiv ℝ h₀ x q+originalMaterialAngularVorticity W x (v x) q+
 (h x (v x)-2*Γ x*ell x)*W x q+
 4*Γ x*ψ x*(F x (v x) q+Γ x*(fderiv ℝ ψ x q-ψ x*h x q))

/-- Compatibility needs only the actual tensor and scalar readings.
Derivatives, including the apparent second-order pieces of the original
flux, transform by the chain rule and symmetry, not as assumptions. -/
theorem the_true_charged_horizon_flux_covector_is_natural_under_the_original_angular_coordinate_change
 (Φ:Y→Y)(x:Y)(smooth:ContDiffAt ℝ ∞ Φ x)
 (Γ Γ' n n' ψ ψ' ell ell':Y→ℝ)(W W' h h':Y→V₁)(F F':Y→V₂)(v v':Y→Y)
 (dn:DifferentiableAt ℝ n' (Φ x))(dψ:DifferentiableAt ℝ ψ' (Φ x))(dW:DifferentiableAt ℝ W' (Φ x))
 (normRead:n=ᶠ[𝓝 x](n' ∘ Φ))(ψRead:ψ=ᶠ[𝓝 x](ψ' ∘ Φ))
 (WRead:W=ᶠ[𝓝 x](fun y=>(W' (Φ y)).comp (fderiv ℝ Φ y)))
 (GRead:Γ x=Γ' (Φ x))(ellRead:ell x=ell' (Φ x))
 (hRead:∀q,h x q=h' (Φ x) (fderiv ℝ Φ x q))
 (FRead:∀p q,F x p q=F' (Φ x) (fderiv ℝ Φ x p) (fderiv ℝ Φ x q))
 (vRead:fderiv ℝ Φ x (v x)=v' (Φ x))(q:Y):
 originalMaterialIntrinsicChargedFluxCovector Γ n ψ ell W h F v x q=
 originalMaterialIntrinsicChargedFluxCovector Γ' n' ψ' ell' W' h' F' v' (Φ x) (fderiv ℝ Φ x q):=by
 let L:=fderiv ℝ Φ x
 have derivative (k k':Y→ℝ)(eq:k=ᶠ[𝓝 x](k' ∘ Φ))(hd:DifferentiableAt ℝ k' (Φ x)):
   fderiv ℝ k x q=fderiv ℝ k' (Φ x) (L q):=by
   have H:=hd.hasFDerivAt.comp x (smooth.differentiableAt (by simp)).hasFDerivAt
   rw [eq.fderiv_eq,H.fderiv];rfl
 have wr:W x q=W' (Φ x) (L q):=congrArg (fun f:V₁=>f q) WRead.eq_of_nhds
 have vort:=pulling_back_the_true_angular_drift_covector_transports_its_material_vorticity_in_every_real_room Φ x smooth W W' dW WRead (v x) q
 unfold originalMaterialIntrinsicChargedFluxCovector
 rw [derivative n n' normRead dn,derivative ψ ψ' ψRead dψ,wr,vort,ψRead.eq_of_nhds,GRead,ellRead,hRead,hRead,FRead,vRead]
 rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.pulling_back_the_true_angular_drift_covector_transports_its_material_vorticity_in_every_real_room
#print axioms EMClassification.C30RSeatEnds.the_true_charged_horizon_flux_covector_is_natural_under_the_original_angular_coordinate_change
