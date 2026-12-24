import TOD2_REALIZATION_MP_SIGNED_REGULAR_FACTOR_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

/-! Actual MP end h₁ from the finite sum, on the signed radial
axis and in ordinary ambient sphere coordinates. This theorem
represents the same H on its punctured physical side; no
unspecified smooth signed extension is introduced. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 2200000

namespace MPCenters
variable {k : ℕ}

theorem actualMPRegularCenterRadius_contDiffAt
    (P : MPCenters k) (i j : Fin k) (x : ℝ×Spatial)
    (sep : P.actualMPBlowupPosition i x.1 x.2≠P.center j) :
    ContDiffAt ℝ ∞ (fun w:ℝ×Spatial=>P.actualMPRegularCenterRadius i j w.1 w.2) x := by
  let D := fun w:ℝ×Spatial=>P.actualMPBlowupPosition i w.1 w.2-P.center j
  have Du (a : Ix3) : ContDiffAt ℝ ∞ (fun w=>D w a) x := by
    change ContDiffAt ℝ ∞ (fun w:ℝ×Spatial=>P.center i a+w.1*w.2 a-P.center j a) x
    fun_prop
  have Q : ContDiffAt ℝ ∞ (fun w=>spatialDot (D w) (D w)) x := by
    unfold spatialDot
    simpa only [Finset.sum_apply] using
      (ContDiffAt.sum (s:=Finset.univ) (fun a _=>(Du a).mul (Du a)))
  change ContDiffAt ℝ ∞ (fun w=>Real.sqrt (spatialDot (D w) (D w))) x
  exact Q.sqrt (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr sep)).ne'

theorem actualMPRegularSignedFactor_contDiffAt
    (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial)
    (sep : ∀j:Fin k,j≠i→P.actualMPBlowupPosition i x.1 x.2≠P.center j) :
    ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2) x := by
  let term := fun j:Fin k=>fun y:ℝ×Spatial=>if j=i then 0 else
    let A := P.actualMPRegularCenterRadius i j y.1 y.2
    let B := P.actualMPRegularBaseRadius i j
    let d := P.center i-P.center j
    (-P.mass j*(2*spatialDot d y.2+y.1*spatialDot y.2 y.2)/(A*B*(A+B)))
  have T (j : Fin k) : ContDiffAt ℝ ∞ (term j) x := by
    by_cases ij : j=i
    · simpa only [term,ij,ite_true] using
        (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ×Spatial=>(0:ℝ)) x)
    · let A := fun y:ℝ×Spatial=>P.actualMPRegularCenterRadius i j y.1 y.2
      let B := P.actualMPRegularBaseRadius i j
      let d := P.center i-P.center j
      have hA := P.actualMPRegularCenterRadius_contDiffAt i j x (sep j ij)
      have B0 : 0<B := P.actualMPRegularBaseRadius_pos i j (Ne.symm ij)
      have A0 : 0<A x := Real.sqrt_pos.2
        (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr (sep j ij)))
      have smoothDot₁ : ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>spatialDot d y.2) x := by
        unfold spatialDot
        simpa only [Finset.sum_apply] using (ContDiffAt.sum (s:=Finset.univ) (by
          intro a _
          change ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>d a*y.2 a) x
          fun_prop))
      have smoothDot₂ : ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>spatialDot y.2 y.2) x := by
        unfold spatialDot
        simpa only [Finset.sum_apply] using (ContDiffAt.sum (s:=Finset.univ) (by
          intro a _
          change ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>y.2 a*y.2 a) x
          fun_prop))
      have num : ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>
          -P.mass j*(2*spatialDot d y.2+y.1*spatialDot y.2 y.2)) x :=
        contDiffAt_const.mul ((contDiffAt_const.mul smoothDot₁).add (contDiffAt_fst.mul smoothDot₂))
      have den : ContDiffAt ℝ ∞ (fun y=>A y*B*(A y+B)) x :=
        (hA.mul contDiffAt_const).mul (hA.add contDiffAt_const)
      simp only [term,ij,ite_false]
      change ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>
        (-P.mass j*(2*spatialDot d y.2+y.1*spatialDot y.2 y.2))/(A y*B*(A y+B))) x
      exact num.div den (mul_pos (mul_pos A0 B0) (add_pos A0 B0)).ne'
  change ContDiffAt ℝ ∞ (fun y=>∑j:Fin k,term j y) x
  simpa only [Finset.sum_apply] using (ContDiffAt.sum (s:=Finset.univ) (fun j _=>T j))

theorem actualMPRegularSignedFactor_at_horizon_smooth
    (P : MPCenters k) (i : Fin k) (n : Spatial) :
    ContDiffAt ℝ ∞ (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2) (0,n) := by
  apply P.actualMPRegularSignedFactor_contDiffAt
  intro j hj
  have h : P.center i≠P.center j := fun q=>hj (P.distinct q).symm
  simpa only [actualMPBlowupPosition,zero_smul,add_zero] using h

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMPRegularCenterRadius_contDiffAt
#print axioms EMClassification.MPCenters.actualMPRegularSignedFactor_contDiffAt
#print axioms EMClassification.MPCenters.actualMPRegularSignedFactor_at_horizon_smooth

