import TOD2_NORM_PLANAR_DIV_R3
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The canceled divergence controls the normal twist in the
same plane, with no smallness assumption on the bounded matrix
divergences. The precise residual is weighted by the actual
radius before being squared. -/
namespace EMClassification
open MeasureTheory Filter Function
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 2200000

theorem killingTail_divergence_pointwise_energy (D G H a b e d K : ℝ)
    (_hK : 0≤K) (_hH : 0≤H)
    (ha : |a|≤K) (hb : |b|≤K)
    (he : |e|≤(|D|+K*|G|)*H)
    (eq : d=2*D^2-a*G^2-2*D*G*b+2*e) :
    D^2≤d+(K+3*K^2)*G^2+3*H^2 := by
  have A := mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (sq_nonneg G)
  have B : 2*D*G*b≤2*|D| *|G| *K := by
    calc
      _ = 2*(D*G*b) := by ring
      _ ≤ 2*|D*G*b| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ _ := by
        simp only [abs_mul]
        have p := mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg D) (abs_nonneg G))
        linarith only [p]
  have E : -(2*e)≤2*(|D|+K*|G|)*H := by
    have X := (abs_le.mp he).1
    linarith only [X]
  have X := sq_nonneg (|D|-2*K*|G|)
  have Y := sq_nonneg (|D|-2*H)
  have Z := sq_nonneg (K*|G|-H)
  have d₀ : |D|^2=D^2 := sq_abs _
  have g₀ : |G|^2=G^2 := sq_abs _
  have gK := congrArg (fun v:ℝ=>K^2*v) g₀
  nlinarith only [A,B,E,X,Y,Z,eq,d₀,gK]

theorem killingTail_divergence_genuine_plane_energy
    (V : NormPlane→NormPlane) (D G H a b e : NormPlane→ℝ) (K : ℝ)
    (mu : Measure NormPlane)
    (hK : 0≤K) (dD : Integrable (fun p=>D p^2) mu)
    (dG : Integrable (fun p=>G p^2) mu) (dH : Integrable (fun p=>H p^2) mu)
    (dV : Integrable (normDiv V) mu) (green : ∫p, normDiv V p ∂mu=0)
    (hH : ∀p,0≤H p) (ha : ∀p,|a p|≤K) (hb : ∀p,|b p|≤K)
    (he : ∀p,|e p|≤(|D p|+K*|G p|)*H p)
    (row : ∀p,normDiv V p=2*D p^2-a p*G p^2-2*D p*G p*b p+2*e p) :
    (∫p, D p^2 ∂mu)≤(K+3*K^2)*(∫p, G p^2 ∂mu)+3*(∫p,H p^2 ∂mu) := by
  have U := dG.const_mul (K+3*K^2)
  have W := dH.const_mul 3
  have E := integral_mono dD ((dV.add U).add W) (fun p=>
    killingTail_divergence_pointwise_energy (D p) (G p) (H p) (a p) (b p) (e p)
      (normDiv V p) K hK (hH p) (ha p) (hb p) (he p) (row p))
  change (∫x, D x^2 ∂mu) ≤ ∫x, (normDiv V x+(K+3*K^2)*G x^2)+3*H x^2 ∂mu at E
  have Q₁ :
      (∫x, (normDiv V x+(K+3*K^2)*G x^2)+3*H x^2 ∂mu)=
        (∫x, normDiv V x+(K+3*K^2)*G x^2 ∂mu)+(∫x,3*H x^2 ∂mu) :=
    integral_add (f:=fun x=>normDiv V x+(K+3*K^2)*G x^2) (g:=fun x=>3*H x^2) (dV.add U) W
  have Q₂ : (∫x, normDiv V x+(K+3*K^2)*G x^2 ∂mu)=
      (∫x,normDiv V x ∂mu)+(∫x,(K+3*K^2)*G x^2 ∂mu) :=
    integral_add (f:=normDiv V) (g:=fun x=>(K+3*K^2)*G x^2) dV U
  rw [Q₁,Q₂,green,zero_add,integral_const_mul,integral_const_mul] at E
  exact E

end
end EMClassification
#print axioms EMClassification.killingTail_divergence_pointwise_energy
#print axioms EMClassification.killingTail_divergence_genuine_plane_energy
