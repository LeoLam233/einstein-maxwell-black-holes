import TOD4_GRAPH_ACTUAL_OUTER_MONOPOLE_LAPSE_R4
import TOD2_NORM_SPATIAL_CHRISTOFFEL
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TOD6_HORIZON_LOG_CHAIN_RULE_R4

open Set Filter Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The leading same P₂ derivative is removed before estimating
σ=Λ/(2m). The two potential corrections retain their own true
first derivatives and no log-free strength is assumed. -/
theorem actualOuter_native_sigma_first_read_cancels_same_P2_jet
    (Λ p B J : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (L0 : 0<Λ x) (p0 : 0≤p x) (m0 : 0<p x+J x)
    (lD : DifferentiableAt ℝ Λ x) (pD : DifferentiableAt ℝ p x)
    (bD : DifferentiableAt ℝ B x) (jD : DifferentiableAt ℝ J x)
    (square : (fun y=>Λ y^2)=ᶠ[𝓝 x](fun y=>p y^2+B y)) :
    let D := fun f=>normCutSpatialPartial f x i
    let m := fun y=>p y+J y
    let σ := fun y=>Λ y/(2*m y)
    Λ x-p x=B x/(Λ x+p x) ∧
    D Λ-D p=((p x-Λ x)*D p+D B/2)/Λ x ∧
    D σ=(m x*(D Λ-D m)+(m x-Λ x)*D m)/(2*(m x)^2) := by
  intro D m σ
  have square0 : Λ x^2=p x^2+B x := square.eq_of_nhds
  have val : Λ x-p x=B x/(Λ x+p x) :=
    (eq_div_iff (add_pos_of_pos_of_nonneg L0 p0).ne').mpr (by nlinarith only [square0])
  have E : 2*Λ x*D Λ=2*p x*D p+D B := by
    have A := ((lD.hasFDerivAt.pow 2).fderiv)
    have B' := (((pD.hasFDerivAt.pow 2).add bD.hasFDerivAt).fderiv)
    have R := congrArg (fun k : SpaceModel→L[ℝ]ℝ=>k (endUnitAxis i)) square.fderiv_eq
    change fderiv ℝ (fun x=>p x^2+B x) x=_ at B'
    rw [A,B'] at R
    simpa only [D,normCutSpatialPartial,_root_.smul_apply,_root_.add_apply,smul_eq_mul,
      nsmul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 by norm_num,pow_one] using R
  have DL : D Λ-D p=((p x-Λ x)*D p+D B/2)/Λ x :=
    (eq_div_iff L0.ne').mpr (by linarith only [E])
  have dm : DifferentiableAt ℝ m x := pD.add jD
  have den : DifferentiableAt ℝ (fun y=>2*m y) x := dm.const_mul 2
  have dn : (fun y=>2*m y) x≠0 := mul_ne_zero (by norm_num) m0.ne'
  have F : D σ=D Λ/(2*m x)-Λ x*D (fun y=>2*m y)/(2*m x)^2 := by
    simpa only [D,σ,normCutSpatialPartial,add_zero] using
      horizon_log_test_quotient_derivative (v:=fun y : SpaceModel=>2*m y)
        (ψ:=Λ) den lD (τ:=0) (by simpa only [add_zero] using dn) (endUnitAxis i)
  have M : D (fun y=>2*m y)=2*D m := by
    exact congrArg (fun k : SpaceModel→L[ℝ]ℝ=>k (endUnitAxis i)) (dm.hasFDerivAt.const_mul (2:ℝ)).fderiv
  refine ⟨val,DL,?_⟩
  rw [F,M]
  field_simp [m0.ne']
  ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_sigma_first_read_cancels_same_P2_jet