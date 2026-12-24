import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! C30R L2144 ff.: exact same tensor under the attached corner
coordinates r=κAB/2, v=(log A)/κ. The r f pole cancels against
2 dv dr before taking any limit. This includes the actual complex
Faraday slots E,J,X and the angular two-form. -/
namespace EMClassification.WedgeEdge
noncomputable section
set_option autoImplicit false

abbrev GNCVector (E:Type*) := (ℝ×ℝ)×E

def quadrantToGNCVector {E:Type*} (κ A B:ℝ) (u:GNCVector E) : GNCVector E :=
  ((u.1.1/(κ*A),κ/2*(B*u.1.1+A*u.1.2)),u.2)

def gncActualMetricValue {E:Type*} (r f:ℝ) (h:E→ℝ) (γ:E→E→ℝ)
    (u w:GNCVector E) : ℝ :=
  u.1.1*w.1.2+w.1.1*u.1.2+r*f*u.1.1*w.1.1+
    r*(u.1.1*h w.2+w.1.1*h u.2)+γ u.2 w.2

def gncQuadrantMetricValue {E:Type*} (B f₁:ℝ) (h:E→ℝ) (γ:E→E→ℝ)
    (u w:GNCVector E) : ℝ :=
  (u.1.1*w.1.2+w.1.1*u.1.2)/2+B^2*f₁/4*u.1.1*w.1.1+
    B/2*(u.1.1*h w.2+w.1.1*h u.2)+γ u.2 w.2

theorem gnc_actual_quadrant_metric_pull_exact {E:Type*}
    (κ A B f₁:ℝ) (k:κ≠0) (a:A≠0) (h:E→ℝ) (γ:E→E→ℝ) (u w:GNCVector E) :
    let r := κ*A*B/2
    gncActualMetricValue r (-2*κ+r*f₁) h γ
      (quadrantToGNCVector κ A B u) (quadrantToGNCVector κ A B w)=
        gncQuadrantMetricValue B f₁ h γ u w := by
  dsimp only [gncActualMetricValue,quadrantToGNCVector,gncQuadrantMetricValue]
  field_simp [k,a]
  ring

def gncActualFaradayValue {E:Type*} (e:ℂ) (J X:E→ℂ) (B:E→E→ℂ)
    (u w:GNCVector E) : ℂ :=
  e*((u.1.1:ℂ)*(w.1.2:ℂ)-(w.1.1:ℂ)*(u.1.2:ℂ))+
    (u.1.2:ℂ)*J w.2-(w.1.2:ℂ)*J u.2+
    (u.1.1:ℂ)*X w.2-(w.1.1:ℂ)*X u.2+B u.2 w.2

def gncQuadrantFaradayValue {E:Type*} (κ A C:ℝ) (e:ℂ) (J X₁:E→ℂ)
    (B:E→E→ℂ) (u w:GNCVector E) : ℂ :=
  e/2*((u.1.1:ℂ)*(w.1.2:ℂ)-(w.1.1:ℂ)*(u.1.2:ℂ))+
    (κ:ℂ)/2*((C:ℂ)*(u.1.1:ℂ)+(A:ℂ)*(u.1.2:ℂ))*J w.2 -
    (κ:ℂ)/2*((C:ℂ)*(w.1.1:ℂ)+(A:ℂ)*(w.1.2:ℂ))*J u.2+
    (C:ℂ)/2*((u.1.1:ℂ)*X₁ w.2-(w.1.1:ℂ)*X₁ u.2)+B u.2 w.2

theorem gnc_actual_quadrant_Faraday_pull_exact {E:Type*}
    (κ A C:ℝ) (k:κ≠0) (a:A≠0) (e:ℂ) (J X X₁:E→ℂ) (B:E→E→ℂ)
    (zero:∀ v,X v=((κ*A*C/2:ℝ):ℂ)*X₁ v) (u w:GNCVector E) :
    gncActualFaradayValue e J X B
      (quadrantToGNCVector κ A C u) (quadrantToGNCVector κ A C w)=
        gncQuadrantFaradayValue κ A C e J X₁ B u w := by
  simp only [gncActualFaradayValue,gncQuadrantFaradayValue,quadrantToGNCVector,zero]
  push_cast
  have K : (κ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr k
  have M : (A:ℂ)≠0 := Complex.ofReal_ne_zero.mpr a
  field_simp [K,M]
  ring

theorem gnc_actual_quadrant_v_r_velocity
    (κ A B a b:ℝ) (k:κ≠0) (pos:0<A) :
    HasDerivAt (fun s:ℝ=>Real.log (A+s*a)/κ) (a/(κ*A)) 0 ∧
      HasDerivAt (fun s:ℝ=>κ*(A+s*a)*(B+s*b)/2) (κ/2*(B*a+A*b)) 0 := by
  have ha : HasDerivAt (fun t:ℝ=>A+t*a) a 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const a |>.const_add A
  have hb : HasDerivAt (fun t:ℝ=>B+t*b) b 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const b |>.const_add B
  have al : A+(0:ℝ)*a≠0 := by simpa using pos.ne'
  constructor
  · apply (((Real.hasDerivAt_log al).comp 0 ha).div_const κ).congr_deriv
    simp
    field_simp [k,pos.ne']
  · apply ((ha.const_mul κ |>.mul hb).div_const 2).congr_deriv
    simp
    ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_quadrant_metric_pull_exact
#print axioms EMClassification.WedgeEdge.gnc_actual_quadrant_Faraday_pull_exact
#print axioms EMClassification.WedgeEdge.gnc_actual_quadrant_v_r_velocity
