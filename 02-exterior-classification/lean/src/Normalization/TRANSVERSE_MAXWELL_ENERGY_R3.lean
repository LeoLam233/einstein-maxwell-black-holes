import TOD2_NORM_PLANAR_SQUARES_R4
import NORMALIZATION_TRANSVERSE_MAXWELL_R2

/-! C30R L530–540. Actual complex transverse row and physical twist
have equal integrated energy after the true vanishing flux.
The ordinary Lebesgue norms refer to the same open full plane. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 3200000

def normTransversePhi₁ (Φ : NormPlane→ℂ) (x : NormPlane) : ℂ := fderiv ℝ Φ x (1,0)
def normTransversePhi₂ (Φ : NormPlane→ℂ) (x : NormPlane) : ℂ := fderiv ℝ Φ x (0,1)

theorem killingTail_same_transverse_Maxwell_energy
    (Φ : NormPlane→ℂ) (ω : NormPlane→NormPlane) (hω : Differentiable ℝ ω)
    (d₁ : Integrable (fun x=>Complex.normSq (normTransversePhi₁ Φ x)))
    (d₂ : Integrable (fun x=>Complex.normSq (normTransversePhi₂ Φ x)))
    (dplus : Integrable (fun x=>Complex.normSq (normTransversePhi₁ Φ x+Complex.I*normTransversePhi₂ Φ x)))
    (twist : ∀x,normDiv (fun y=>((ω y).2,-(ω y).1)) x=
      4*((starRingEnd ℂ) (normTransversePhi₁ Φ x)*normTransversePhi₂ Φ x).im)
    (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (tail : ∀r:ℝ,1≤r→∀u∈Icc (-r) r,
      |(ω (r,u)).2|≤C*r^(-1-δ:ℝ) ∧ |(ω (-r,u)).2|≤C*r^(-1-δ:ℝ) ∧
      |(ω (u,r)).1|≤C*r^(-1-δ:ℝ) ∧ |(ω (u,-r)).1|≤C*r^(-1-δ:ℝ)) :
    (∫x,Complex.normSq (normTransversePhi₁ Φ x+Complex.I*normTransversePhi₂ Φ x))=
      (∫x,Complex.normSq (normTransversePhi₁ Φ x))+(∫x,Complex.normSq (normTransversePhi₂ Φ x)) := by
  let V : NormPlane→NormPlane := fun y=>((ω y).2,-(ω y).1)
  let P : NormPlane→ℝ := fun x=>Complex.normSq (normTransversePhi₁ Φ x)
  let Q : NormPlane→ℝ := fun x=>Complex.normSq (normTransversePhi₂ Φ x)
  let U : NormPlane→ℝ := fun x=>Complex.normSq (normTransversePhi₁ Φ x+Complex.I*normTransversePhi₂ Φ x)
  have eq (x : NormPlane) : U x=P x+Q x-(1/2)*normDiv V x := by
    have A := killingTail_transverse_defect_normSq (normTransversePhi₁ Φ x) (normTransversePhi₂ Φ x)
    have B := twist x
    change normDiv V x=4*_ at B
    change _=P x+Q x- (1/2)*normDiv V x
    dsimp [U,P,Q] at A ⊢
    linarith only [A,B]
  have dV : Integrable (normDiv V) := by
    have F : normDiv V=(fun x=>(2:ℝ)*(P x+Q x-U x)) :=
      funext (fun x=>by linarith only [eq x])
    rw [F]
    exact ((d₁.add d₂).sub dplus).const_mul 2
  have green := killingTail_planar_vanishing_actual_square_flux V (hω.snd.prodMk hω.fst.neg)
    dV δ C hδ hC (fun r hr u hu=>by simpa [V,abs_neg] using tail r hr u hu)
  change (∫x,U x)=(∫x,P x)+(∫x,Q x)
  calc
    _ = ∫x,P x+Q x-(1/2)*normDiv V x := integral_congr_ae (Eventually.of_forall eq)
    _ = (∫x,P x+Q x)-(∫x,(1/2)*normDiv V x) :=
      integral_sub (f:=fun x=>P x+Q x) (g:=fun x=>(1/2)*normDiv V x) (d₁.add d₂) (dV.const_mul (1/2))
    _ = _ := by rw [integral_add d₁ d₂,integral_const_mul,green,mul_zero,sub_zero]

end
end EMClassification
#print axioms EMClassification.killingTail_same_transverse_Maxwell_energy
