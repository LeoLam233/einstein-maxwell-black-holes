import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Read a general covector in the same corotating cylindrical
model. No angular slope is set to zero for the inverse metric
or pressure. The lapse uses the original time-plus-Y generator. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualNHCylindricalCovector
    (a b : ℝ) (p : E→L[ℝ]ℝ) (u : actualNHSpacetimePhase E) : ℝ :=
  a*u.1+b*u.2.1+p u.2.2

def actualNHCylindricalRaisedCovector
    (Γ x : ℝ) (W : E) (a b : ℝ) (p : E→L[ℝ]ℝ) (pSharp : E) :
    actualNHSpacetimePhase E :=
  let c := (x*p W-a)/(Γ*x^2)
  (c,x^2*b/Γ,pSharp-(x*c) • W)

theorem actualNH_true_cylindrical_inverse_reads_same_general_covector
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (G : 0<Γ) (X : 0<x) (W : E)
    (a b : ℝ) (p : E→L[ℝ]ℝ) (pSharp : E) (lift : γ pSharp=p)
    (u : actualNHSpacetimePhase E) :
    actualNHDegenerateStaticTimeModel γ Γ x W
      (actualNHCylindricalRaisedCovector Γ x W a b p pSharp) u=
      actualNHCylindricalCovector a b p u := by
  let n := actualNHCylindricalRaisedCovector Γ x W a b p pSharp
  have H : n.2.2+(x*n.1) • W=pSharp :=
    sub_add_cancel _ _
  unfold actualNHDegenerateStaticTimeModel actualNHCylindricalCovector
  change Γ*(-x^2*n.1*u.1+n.2.1*u.2.1/x^2)+γ (n.2.2+(x*n.1) • W) (u.2.2+(x*u.1) • W)=_
  rw [H,lift,map_add,map_smul,smul_eq_mul]
  change Γ*(-x^2*((x*p W-a)/(Γ*x^2))*u.1+(x^2*b/Γ)*u.2.1/x^2)+
    (p u.2.2+(x*u.1)*p W)=_
  field_simp [G.ne',X.ne']
  ring

theorem actualNH_true_cylindrical_general_pressure_reads_all_slots
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (G : 0<Γ) (X : 0<x) (W : E)
    (a b : ℝ) (p : E→L[ℝ]ℝ) (pSharp : E) (lift : γ pSharp=p) :
    let n := actualNHCylindricalRaisedCovector Γ x W a b p pSharp;
    -actualNHDegenerateStaticTimeModel γ Γ x W n n=
      (a-x*p W)^2/(Γ*x^2)-x^2*b^2/Γ-p pSharp := by
  intro n
  rw [actualNH_true_cylindrical_inverse_reads_same_general_covector γ Γ x G X W a b p pSharp lift n]
  unfold actualNHCylindricalCovector
  change -(a*((x*p W-a)/(Γ*x^2))+b*(x^2*b/Γ)+
    p (pSharp-(x*((x*p W-a)/(Γ*x^2))) • W))=_
  rw [map_sub,map_smul,smul_eq_mul]
  field_simp [G.ne',X.ne']
  ring

theorem actualNH_true_cylindrical_lapse_reads_same_angular_generator
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x : ℝ) (G : 0<Γ) (X : 0<x) (W : E)
    (a b : ℝ) (p : E→L[ℝ]ℝ) (pSharp : E) (lift : γ pSharp=p)
    (A : ℝ) (Y : E)
    (n : actualNHSpacetimePhase E)
    (normal : n= -(Real.sqrt ((a-x*p W)^2/(Γ*x^2)-x^2*b^2/Γ-p pSharp))⁻¹ •
      actualNHCylindricalRaisedCovector Γ x W a b p pSharp) :
    -actualNHDegenerateStaticTimeModel γ Γ x W n (A,0,Y)=
      (a*A+p Y)/Real.sqrt ((a-x*p W)^2/(Γ*x^2)-x^2*b^2/Γ-p pSharp) := by
  let r := Real.sqrt ((a-x*p W)^2/(Γ*x^2)-x^2*b^2/Γ-p pSharp)
  let v := actualNHCylindricalRaisedCovector Γ x W a b p pSharp
  have H : actualNHDegenerateStaticTimeModel γ Γ x W ((-r⁻¹) • v) (A,0,Y)=
      (-r⁻¹)*actualNHDegenerateStaticTimeModel γ Γ x W v (A,0,Y) := by
    unfold actualNHDegenerateStaticTimeModel
    change Γ*(-x^2*((-r⁻¹)*v.1)*A+((-r⁻¹)*v.2.1)*0/x^2)+
      γ ((-r⁻¹) • v.2.2+(x*((-r⁻¹)*v.1)) • W) (Y+(x*A) • W)=_
    have E : (-r⁻¹) • v.2.2+(x*((-r⁻¹)*v.1)) • W=
        (-r⁻¹) • (v.2.2+(x*v.1) • W) := by
      rw [smul_add,smul_smul]
      congr 2
      ring
    rw [E,map_smul,smul_apply,smul_eq_mul]
    ring
  change n=(-r⁻¹) • v at normal
  rw [normal,H]
  unfold v
  rw [actualNH_true_cylindrical_inverse_reads_same_general_covector γ Γ x G X W a b p pSharp lift]
  unfold actualNHCylindricalCovector
  change -(-r⁻¹*(a*A+b*0+p Y))=(a*A+p Y)/r
  rw [div_eq_mul_inv]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_cylindrical_inverse_reads_same_general_covector
#print axioms EMClassification.Tod4.actualNH_true_cylindrical_general_pressure_reads_all_slots
#print axioms EMClassification.Tod4.actualNH_true_cylindrical_lapse_reads_same_angular_generator
