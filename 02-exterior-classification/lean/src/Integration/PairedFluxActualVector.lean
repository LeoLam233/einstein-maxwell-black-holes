import integration_tod3.PairedFluxActualSlot
import integration_tod3.PairedFluxTracefree
import integration_tod3.PairedFluxVScalar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! C30R L4576–4589 and L4662–4674: calculate d(t) from the same two
physical lapse/potential derivative rows. No estimate of this cross
term is assumed in this module. -/
namespace EMClassification.Tod3.PairedGeometry

open EMClassification.PairedFlux

noncomputable section

def EStar (S : ActualPairSlot) (E : V3) (b : ℝ) : V3 := E-(b/2) • S.c

def sourceV (S : ActualPairSlot) (K : M3) (X : V3) (b : ℝ) : V3 :=
  matrixAt K X+pRaw S.a S.j S.E₁ S.B₁+
    S.r • ((-b) • S.Q₀+S.σ • cross3 X S.Q₀)+
    (b*(1+S.σ^2)) • S.C+(S.σ*(1-2*S.ρ)) • cross3 X S.C

theorem physical_slot_scaled_fields (S : ActualPairSlot) :
    S.c=(2*S.δ) • S.C ∧ pRaw S.a S.j S.E₁ S.B₁=S.r • S.P ∧
    S.magnetic=(2*S.ρ) • S.C-S.r • S.Q₀ := by
  have pc : 2*S.δ≠0 := (mul_pos (by norm_num) S.δ_pos).ne'
  have cc : S.c=(2*S.δ) • S.C := by
    unfold ActualPairSlot.C
    rw [smul_smul,mul_inv_cancel₀ pc,one_smul]
  have e := source_rotation S.a S.j S.E₁ S.B₁
  have pq : qRaw S.a S.j S.E₁ S.B₁=S.r • S.Q₀-(S.r^2*S.δ) • S.C := by
    have qr : S.r • (rotate S.a S.j S.E₁ S.B₁).2 = qRaw S.a S.j S.E₁ S.B₁ := e.2.2
    rw [←qr]
    unfold ActualPairSlot.Q₀
    rw [smul_add,smul_smul,show S.r*(S.r*S.δ)=S.r^2*S.δ by ring,add_sub_cancel_right]
  have m : S.m*(2*S.δ)+S.r^2*S.δ=2*S.ρ := by
    rw [S.r_sq,S.rho_from_mass]
    unfold ActualPairSlot.ℓ
    ring
  refine ⟨cc,e.2.1.symm,?_⟩
  rw [S.B_exact,cc,pq,smul_smul,←m,add_smul]
  abel

theorem actual_threshold_derivative {p n : ℝ→ℝ} {x dp dn : ℝ}
    (d : p x+2≠0) (hp : HasDerivAt p dp x) (hn : HasDerivAt n dn x) :
    HasDerivAt (fun y => (4/5)*(n y/(p y+2)))
      ((4/5)*(p x+2)⁻¹*(dn-(n x*(p x+2)⁻¹)*dp)) x := by
  have p2 : HasDerivAt (fun y=>p y+2) dp x := hp.add_const 2
  have hh := (hn.div p2 d).const_mul (4/5)
  convert hh using 1
  field_simp [d]

theorem actual_threshold_field (S : ActualPairSlot) (K : M3) (X E dp dn : V3) (b : ℝ)
    (hp : dp=S.n • E-cross3 X S.magnetic)
    (hn : dn=S.p • E-matrixAt K X-b • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-
      (S.n/2) • cross3 X S.c) :
    dn-S.σ • dp = (S.p-S.n*S.σ) • EStar S E b-sourceV S K X b := by
  obtain ⟨hc,_,hB⟩ := physical_slot_scaled_fields S
  have p : S.p*S.δ=2*S.ρ-1 := by
    have h := S.scale_p
    unfold ActualPairSlot.ρ
    linarith only [h]
  have n : S.n*S.δ=S.σ := rfl
  rw [hp,hn,hB,hc]
  unfold EStar sourceV
  rw [hc]
  funext i
  fin_cases i <;> simp [cross3, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;>
    (first
      | linear_combination (b*S.C 0)*p+(-b*S.σ*S.C 0-(X 1*S.C 2-X 2*S.C 1))*n
      | linear_combination (b*S.C 1)*p+(-b*S.σ*S.C 1-(X 2*S.C 0-X 0*S.C 2))*n
      | linear_combination (b*S.C 2)*p+(-b*S.σ*S.C 2-(X 0*S.C 1-X 1*S.C 0))*n)

def sourceG (S : ActualPairSlot) (EStarV dt : V3) : ℝ :=
  S.H S.t+(1-S.t^2)*sq3 EStarV-2*dot3 dt EStarV

theorem actual_sourceG_mixed (S : ActualPairSlot) (EStarV V : V3) :
    sourceG S EStarV ((4/5*S.δ) • ((S.p-S.n*S.σ) • EStarV-V)) =
      S.H S.t+2*(4/5)*S.δ*dot3 V EStarV+(4/5)^2*capitalT S.δ (S.σ^2)*sq3 EStarV := by
  have c := source_T_exact (n:=S.n) (σ:=S.σ) S.scale_p rfl
  change 1-S.t^2 - 2*(4/5)*S.δ*(S.p-S.n*S.σ) = _ at c
  unfold sourceG sq3 dot3
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination (EStarV 0*EStarV 0+EStarV 1*EStarV 1+EStarV 2*EStarV 2)*c

#print axioms physical_slot_scaled_fields
#print axioms actual_threshold_derivative
#print axioms actual_threshold_field
#print axioms actual_sourceG_mixed

end
end EMClassification.Tod3.PairedGeometry
