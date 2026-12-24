import TOD2_NORM_ACTUAL_TRANSVERSE_VERTICAL_PRICE_IDENTITY_R3
import TOD2_NORM_ACTUAL_MIXED_SOURCE_PAYS_PLANAR_HELICITY_R2
import TOD2_NORM_TRANSVERSE_REMAINDER_POINTWISE_R5

/-! C30R (2.22), on a collar in the original physical
coordinates. Evaluate precisely the two derivatives of
the pulled twist and charge their difference to the two
actual Maxwell components; then pay every metric term. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4580
set_option maxHeartbeats 4100000
local notation "E" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "d" => normTransverseActualDirectional
local notation "w" => normTransverseVerticalDirection
local notation "u" => normTransverseHorizDirection

theorem norm_physical_mixed_twist_from_same_collar_at
    (P:E→V) (W M N:SectionCovector V) (x:E)
    (P₂:ContDiffAt ℝ 2 P x) (W₁:DifferentiableAt ℝ W (P x))
    (src:∀a b,sectionExteriorAt W (P x) a b=
      4*(M (P x) a*N (P x) b-M (P x) b*N (P x) a))
    (f:E→ℝ) (A ell:E→Fin 2→ℝ) (C:E→Fin 2→Fin 2→ℝ)
    (hf:ContDiffAt ℝ 2 f x)
    (hA:∀i,DifferentiableAt ℝ (fun y=>A y i) x)
    (hL:∀i,DifferentiableAt ℝ (fun y=>ell y i) x)
    (hC:∀i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (physical:∀i,(fun y=>sectionPullOne P W y (u i))=ᶠ[𝓝 x]
      (fun y=>A y i*sectionPullOne P W y w+
        ∑j,C y i j*(d y (u j) f-A y j*d y w f)+f y*ell y i))
    (R K κ ε L X:ℝ) (r:0<R) (k:1≤K) (hr:0≤κ)
    (main:R*(8*L*X)≤K*ε*X)
    (mv:|M (P x) (fderiv ℝ P x w)|≤L)
    (nv:|N (P x) (fderiv ℝ P x w)|≤L)
    (φ₁:Fin 2→ℂ)
    (phi:∀i,φ₁ i=(M (P x) (fderiv ℝ P x (u i)):ℂ)+
      Complex.I*(N (P x) (fderiv ℝ P x (u i)):ℂ))
    (phic:∀i,‖φ₁ i‖≤X)
    (a₀:∀i,|A x i|≤K) (a₁:∀i,R*|d x w (fun y=>A y i)|≤K*κ)
    (c₀:∀i j,|C x i j|≤K) (c₁:∀i j,R*|d x w (fun y=>C y i j)|≤K*κ)
    (dw:R^2*|d x w (fun y=>sectionPullOne P W y w)|≤K*κ)
    (gw:R^2*|d x w (fun y=>d y w f)|≤K*κ)
    (l₀:∀i,R*|ell x i|≤K*κ) (l₁:∀i,R^2*|d x w (fun y=>ell y i)|≤K*κ) :
    let D := fun y=>sectionPullOne P W y w
    let G := fun y=>d y w f
    let U := fun j=>d x (u j) f
    let B := |D x|+(|A x 0|/R+|A x 1|/R)+(|U 0|+|U 1|)+|G x|+|f x|/R
    ∀i,R*|d x (u i) D-∑j,C x i j*d x (u j) G|≤12*(K*K*κ)*B+K*ε*X := by
  intro D G U B i
  let S := fun j=>d x w (fun y=>sectionPullOne P W y (u j))-d x (u j) D
  have L₀ : 0≤L := (abs_nonneg _).trans mv
  have paid : R*|S i|≤K*ε*X := by
    have a := norm_actual_mixed_source_cost_from_same_planar_scalar P W M N x P₂ W₁ i src L mv nv (φ₁ i) (phi i)
    change |S i|≤8*L*‖φ₁ i‖ at a
    have b := mul_le_mul_of_nonneg_left (phic i) (mul_nonneg (by norm_num : (0:ℝ)≤8) L₀)
    exact (mul_le_mul_of_nonneg_left (a.trans b) r.le).trans main
  have pull : DifferentiableAt ℝ (sectionPullOne P W) x :=
    (W₁.comp x (P₂.differentiableAt (by decide))).clm_comp
      ((P₂.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
  have dD : DifferentiableAt ℝ D x :=
    (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp x pull
  have e := norm_actual_transverse_D_gradient_exact f D A ell
    (fun y j=>sectionPullOne P W y (u j)) C x hf dD hA hL hC S (fun _=>rfl) physical i
  let rem := d x w (fun y=>A y i)*D x+A x i*d x w D+
    (∑j,d x w (fun y=>C y i j)*(U j-A x j*G x))-
    (∑j,C x i j*(d x w (fun y=>A y j)*G x+A x j*d x w G))+
    G x*ell x i+f x*d x w (fun y=>ell y i)-S i
  have eq : d x (u i) D-∑j,C x i j*d x (u j) G=rem := by
    change d x (u i) D=(∑j,C x i j*d x (u j) G)+rem at e
    rw [e]
    ring
  rw [eq]
  exact norm_mixed_twist_remainder_pointwise R K κ ε (D x) (d x w D) (G x) (d x w G)
    (f x) (ell x i) (d x w (fun y=>ell y i)) (S i) X (A x)
    (fun j=>d x w (fun y=>A y j)) U (C x i) (fun j=>d x w (fun y=>C y i j)) i
    r k hr a₀ a₁ (c₀ i) (c₁ i) dw gw (l₀ i) (l₁ i) paid

end
end EMClassification
#print axioms EMClassification.norm_physical_mixed_twist_from_same_collar_at
