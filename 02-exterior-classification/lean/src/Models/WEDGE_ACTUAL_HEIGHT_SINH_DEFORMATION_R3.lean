import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! C30R L1801–L1821: the true chain-rule conormal of the
deformed acausal graph. In particular the margin produced by the
temporal term dominates the cone motion estimated in the original
real sinh value; the order of choosing a and ε is preserved. -/
namespace EMClassification.WedgeEdge
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def originalTemporalHeightDeformation
    (s:E→ℝ) (τ:ℝ×E→ℝ) (a ε:ℝ) : E→ℝ :=
  fun y=>s y-ε*Real.sinh (a*τ (s y,y))

theorem original_deformed_height_actual_conormal
    (s:E→ℝ) (τ:ℝ×E→ℝ) (a ε:ℝ) (y:E) (hs:DifferentiableAt ℝ s y)
    (hτ:DifferentiableAt ℝ τ (s y,y)) (v:ℝ×E) :
    let c:=ε*a*Real.cosh (a*τ (s y,y))
    let p:=fderiv ℝ τ (s y,y)
    let ℓ:=v.1-fderiv ℝ s y v.2
    v.1-fderiv ℝ (originalTemporalHeightDeformation s τ a ε) y v.2 =
      (1-c*p (1,0))*ℓ+c*p v := by
  let ds := fderiv ℝ s y
  let p := fderiv ℝ τ (s y,y)
  let S : E→L[ℝ](ℝ×E) := ds.prod (ContinuousLinearMap.id ℝ E)
  have sG : HasFDerivAt (fun z=>(s z,z)) S y :=
    hs.hasFDerivAt.prodMk (hasFDerivAt_id y)
  have Hτ : HasFDerivAt τ p ((fun z:E=>(s z,z)) y) := hτ.hasFDerivAt
  have G : HasFDerivAt (fun z=>τ (s z,z)) (p.comp S) y := by
    have q := HasFDerivAt.comp (f:=fun z:E=>(s z,z)) y Hτ sG
    exact q
  let A : ℝ→L[ℝ]ℝ := a • ContinuousLinearMap.id ℝ ℝ
  let R : ℝ→L[ℝ]ℝ := ε • ContinuousLinearMap.id ℝ ℝ
  have aG : HasFDerivAt (fun z=>a*τ (s z,z)) (A.comp (p.comp S)) y :=
    A.hasFDerivAt.comp y G
  have Z := (Real.hasDerivAt_sinh (a*τ (s y,y))).hasFDerivAt.comp y aG
  have J : HasFDerivAt (fun z=>ε*Real.sinh (a*τ (s z,z))) _ y :=
    R.hasFDerivAt.comp y Z
  have D := hs.hasFDerivAt.sub J
  change HasFDerivAt (originalTemporalHeightDeformation s τ a ε) _ y at D
  rw [D.fderiv]
  have Q : v=(v.1-ds v.2) • ((1,0):ℝ×E)+(ds v.2,v.2) := by
    apply Prod.ext
    · change v.1=(v.1-ds v.2)*1+ds v.2
      ring
    · change v.2=(v.1-ds v.2) • (0:E)+v.2
      simp
  have pv : p v=(v.1-ds v.2)*p (1,0)+p (ds v.2,v.2) := by
    conv_lhs => rw [Q]
    rw [map_add,map_smul,smul_eq_mul]
  change v.1-(ds v.2-
      (R.comp ((ContinuousLinearMap.toSpanSingleton ℝ (Real.cosh (a*τ (s y,y)))).comp
        (A.comp (p.comp S)))) v.2)=_
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    S,A,R,smul_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul]
  change v.1-(ds v.2-ε*((a*p (ds v.2,v.2))*Real.cosh (a*τ (s y,y))))=
    (1-ε*a*Real.cosh (a*τ (s y,y))*p (1,0))*(v.1-ds v.2)+
      ε*a*Real.cosh (a*τ (s y,y))*p v
  rw [pv]
  ring

theorem original_deformed_height_positive_after_cone_motion
    (a ε δ C τ ℓ t d:ℝ)
    (a0:0<a) (ε0:0<ε) (C0:0≤C) (large:C<a*δ)
    (old:0≤ℓ) (temporal:δ≤d)
    (small:0≤1-ε*a*Real.cosh (a*τ)*t) :
    0<(1-ε*a*Real.cosh (a*τ)*t)*ℓ+ε*a*Real.cosh (a*τ)*d-
      C*ε*|Real.sinh (a*τ)| := by
  let z := a*τ
  have cc : 0<Real.cosh z := Real.cosh_pos z
  have sc : |Real.sinh z|≤Real.cosh z := by
    rw [abs_le]
    have T := Real.cosh_sq_sub_sinh_sq z
    constructor <;> nlinarith only [T,cc]
  have Z : 0<ε*Real.cosh z := mul_pos ε0 cc
  have margin := mul_lt_mul_of_pos_right large Z
  have V := mul_le_mul_of_nonneg_left temporal (by positivity : 0≤ε*a*Real.cosh z)
  have loss := mul_le_mul_of_nonneg_left sc (mul_nonneg C0 ε0.le)
  have keep := mul_nonneg small old
  nlinarith only [keep,margin,V,loss]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_deformed_height_actual_conormal
#print axioms EMClassification.WedgeEdge.original_deformed_height_positive_after_cone_motion
