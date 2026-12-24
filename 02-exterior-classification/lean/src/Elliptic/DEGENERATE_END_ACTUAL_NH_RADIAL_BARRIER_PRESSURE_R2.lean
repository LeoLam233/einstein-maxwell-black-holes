import TOD4_DEGENERATE_END_ACTUAL_NH_GENERAL_PRESSURE_LAPSE_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_TIME_DUAL_SCALE_R2

/-! C30R degenerate barrier pressure and radial flux are read
from the same physical metric dual of dt−b′dx. The angular shift
enters the true covector but drops from this radial row. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualNHDegenerateRadialDual (Γ x : ℝ) : actualNHSpacetimePhase E := (0,x^2/Γ,0)

theorem actualNH_true_radial_covector_dual_in_same_corotating_metric
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (G : 0<Γ) (X : 0<x) (W : E)
    (v : actualNHSpacetimePhase E) :
    actualNHDegenerateStaticTimeModel γ Γ x W (actualNHDegenerateRadialDual Γ x) v=v.2.1 := by
  unfold actualNHDegenerateStaticTimeModel actualNHDegenerateRadialDual
  simp only [mul_zero,zero_mul,zero_add,zero_smul,map_zero,
    zero_apply,add_zero]
  field_simp [G.ne',X.ne']

theorem actualNH_same_radial_barrier_conormal_pressure_and_density_flux
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x d b' : ℝ) (G : 0<Γ) (X : 0<x) (W : E)
    (H : 0<1-x^4*b'^2) :
    let a := actualNHDegenerateTimeDual Γ x W-b' • (actualNHDegenerateRadialDual Γ x : actualNHSpacetimePhase E)
    let P := -actualNHDegenerateStaticTimeModel γ Γ x W a a
    P=(1-x^4*b'^2)/(Γ*x^2) ∧
      (Γ*d)*(-a.2.1/Real.sqrt P)=d*Real.sqrt Γ*x^3*b'/Real.sqrt (1-x^4*b'^2) := by
  intro a P
  let n := actualNHCylindricalRaisedCovector Γ x W 1 (-b') (0:E→L[ℝ]ℝ) (0:E)
  have nR : n=a := by
    apply Prod.ext
    · change (x*0-1)/(Γ*x^2)=(-1)/(Γ*x^2)-b'*0
      ring
    · apply Prod.ext
      · change x^2*(-b')/Γ=0-b'*(x^2/Γ)
        ring
      · change (0:E)-(x*((x*0-1)/(Γ*x^2))) • W=(x/(Γ*x^2)) • W-b' • (0:E)
        rw [smul_zero,sub_zero,zero_sub,←neg_smul]
        congr 1
        ring
  have P' : P=(1-x^4*b'^2)/(Γ*x^2) := by
    change -actualNHDegenerateStaticTimeModel γ Γ x W a a=_
    rw [←nR]
    have p := actualNH_true_cylindrical_general_pressure_reads_all_slots γ Γ x G X W
      1 (-b') (0:E→L[ℝ]ℝ) (0:E) (map_zero γ)
    change -actualNHDegenerateStaticTimeModel γ Γ x W n n=
      (1-x*0)^2/(Γ*x^2)-x^2*(-b')^2/Γ-0 at p
    rw [p]
    field_simp [G.ne',X.ne']
    ring
  refine ⟨P',?_⟩
  rw [P',Real.sqrt_div H.le,Real.sqrt_mul G.le,Real.sqrt_sq X.le]
  change (Γ*d)*(-(0-b'*(x^2/Γ))/(Real.sqrt (1-x^4*b'^2)/(Real.sqrt Γ*x)))=_
  have E := (Real.sqrt_pos.mpr G).ne'
  have K := (Real.sqrt_pos.mpr H).ne'
  field_simp [G.ne',X.ne',E,K]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_radial_covector_dual_in_same_corotating_metric
#print axioms EMClassification.Tod4.actualNH_same_radial_barrier_conormal_pressure_and_density_flux
