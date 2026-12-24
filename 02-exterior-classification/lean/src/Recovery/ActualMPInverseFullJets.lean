import integration_tod3.PhysicalMPInverse
import integration_tod3.RecoveryActualDevelopedPotential

/-! The C30R static inverse on one genuine written space-time
chart. The old metric and its real Maxwell tensor are read from
one actual inverse rank map. The differential in the Maxwell
potential is a true Fréchet derivative, not a formal radial slot. -/
namespace EMClassification.Tod3.Recovery
open Set Filter
open scoped Topology BigOperators
noncomputable section

theorem actual_MP_Maxwell_potential_full_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : E→ℝ) (x : E) (dN : E→L[ℝ]ℝ) (Np : 0<N x) (DN : HasFDerivAt N dN x) :
    HasFDerivAt (fun y=>(1+(N y)⁻¹)⁻¹) (mpScale (N x) • dN) x := by
  have nz := Np.ne'
  have t : 1+(N x)⁻¹≠0 := by
    have h := inv_pos.mpr Np
    linarith
  have Ninv := ((hasDerivAt_id (N x)).inv nz).comp_hasFDerivAt x DN
  have S := Ninv.const_add 1
  have H := ((hasDerivAt_id (1+(N x)⁻¹)).inv t).comp_hasFDerivAt x S
  refine H.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,smul_eq_mul,id_eq]
  have q : (1+(N x)⁻¹)*N x=1+N x := by
    rw [add_mul,one_mul,inv_mul_cancel₀ nz,add_comm]
  have K : (-1/(1+(N x)⁻¹)^2)*(-1/(N x)^2)=mpScale (N x) := by
    unfold mpScale
    rw [div_mul_div_comm,neg_mul_neg,one_mul,←mul_pow,q,one_div]
  rw [←mul_assoc,K]

theorem actual_MP_original_metric_full_static_inverse
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E) (dt : E→ₗ[ℝ]ℝ) (dy : Ix3→E→ₗ[ℝ]ℝ)
    (dtT : dt T=1) (dyT : ∀ i,dy i T=0) (N : ℝ) (Np : 0<N)
    (g : E→E→ℝ)
    (actual : ∀ v w,
      g v w=(mpScale N)⁻¹*
        (-N^2*dt (EMClassification.StationaryRotation.rankOneInv T ((1-mpScale N) • dt) v)*
          dt (EMClassification.StationaryRotation.rankOneInv T ((1-mpScale N) • dt) w)+
          (N⁻¹)^2*(∑ i : Ix3,
            dy i (EMClassification.StationaryRotation.rankOneInv T ((1-mpScale N) • dt) v)*
            dy i (EMClassification.StationaryRotation.rankOneInv T ((1-mpScale N) • dt) w)))) :
    ∀ v w,g v w=-(1+N⁻¹)⁻¹^2*dt v*dt w+
      (1+N⁻¹)^2*(∑ i : Ix3,dy i v*dy i w) := by
  let D := mpScale N
  let B := EMClassification.StationaryRotation.rankOneInv T ((1-D) • dt)
  have a (v : E) : dt (B v)=D*dt v :=
    (static_rank_inverse_basic_forms T dt (0:E→ₗ[ℝ]ℝ) dtT (by simp) D v).1
  have s (i : Ix3) (v : E) : dy i (B v)=dy i v :=
    (static_rank_inverse_basic_forms T dt (dy i) dtT (dyT i) D v).2
  intro v w
  rw [actual]
  change D⁻¹*(-N^2*dt (B v)*dt (B w)+(N⁻¹)^2*(∑ i : Ix3,dy i (B v)*dy i (B w)))=_
  rw [a,a]
  simp only [s]
  have Nn : 1+N≠0 := by linarith
  have Nv : 1+N⁻¹≠0 := by have q := inv_pos.mpr Np; linarith
  dsimp [D,mpScale]
  field_simp [Np.ne',Nn,Nv]
  ring

theorem actual_MP_original_Maxwell_from_actual_N_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : E→ℝ) (x T : E) (dt dN : E→L[ℝ]ℝ)
    (np : 0<N x) (dn : HasFDerivAt N dN x) (tT : dt T=1) (nT : dN T=0)
    (F : E→E→ℝ)
    (actual : ∀ v w,
      let B := EMClassification.StationaryRotation.rankOneInv T
        ((1-mpScale (N x)) • dt.toLinearMap)
      F v w=dN (B v)*dt (B w)-dN (B w)*dt (B v)) :
    ∀ v w,
      F v w=fderiv ℝ (fun y=>(1+(N y)⁻¹)⁻¹) x v*dt w-
        fderiv ℝ (fun y=>(1+(N y)⁻¹)⁻¹) x w*dt v := by
  intro v w
  have H := actual_MP_two_form_inverse T dt.toLinearMap dN.toLinearMap tT nT (N x) v w
  let B := EMClassification.StationaryRotation.rankOneInv T ((1-mpScale (N x)) • dt.toLinearMap)
  change dN (B v)*dt (B w)-dN (B w)*dt (B v)=mpScale (N x)*(dN v*dt w-dN w*dt v) at H
  rw [actual v w]
  change dN (B v)*dt (B w)-dN (B w)*dt (B v)=_
  rw [H,(actual_MP_Maxwell_potential_full_fderiv N x dN np dn).fderiv]
  simp only [smul_apply,smul_eq_mul]
  ring

#print axioms actual_MP_Maxwell_potential_full_fderiv
#print axioms actual_MP_original_metric_full_static_inverse
#print axioms actual_MP_original_Maxwell_from_actual_N_fderiv
end
end EMClassification.Tod3.Recovery
