import TOD2_REALIZATION_MP_SIGNED_SMOOTH_COLLAR_R2
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The original finite MP centre factor is genuinely real
analytic across signed radius zero. Positivity is only used
for the other-centre Euclidean distances, never for r. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2400000

theorem norm_real_analytic_positive_sqrt (x : ℝ) (h : 0<x) : AnalyticAt ℝ Real.sqrt x := by
  have log := analyticAt_log h
  have A : AnalyticAt ℝ (fun y:ℝ=>Real.exp (Real.log y*(1/2))) x :=
    (log.mul analyticAt_const).rexp'
  refine A.congr ?_
  filter_upwards [Ioi_mem_nhds h] with y hy
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]

private theorem norm_mp_analytic_fst (x : ℝ×Spatial) :
    AnalyticAt ℝ (fun y:ℝ×Spatial=>y.1) x :=
  (ContinuousLinearMap.fst ℝ ℝ Spatial).analyticAt x

private theorem norm_mp_analytic_snd_coordinate (x : ℝ×Spatial) (i : Ix3) :
    AnalyticAt ℝ (fun y:ℝ×Spatial=>y.2 i) x :=
  (((ContinuousLinearMap.proj (R:=ℝ) i : Spatial→L[ℝ]ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ Spatial))).analyticAt x

namespace MPCenters
variable {k : ℕ}

theorem actualMPRegularCenterRadius_analyticAt
    (P : MPCenters k) (i j : Fin k) (x : ℝ×Spatial)
    (sep : P.actualMPBlowupPosition i x.1 x.2≠P.center j) :
    AnalyticAt ℝ (fun w:ℝ×Spatial=>P.actualMPRegularCenterRadius i j w.1 w.2) x := by
  let D := fun w:ℝ×Spatial=>P.actualMPBlowupPosition i w.1 w.2-P.center j
  have Du (a : Ix3) : AnalyticAt ℝ (fun w=>D w a) x := by
    change AnalyticAt ℝ (fun w:ℝ×Spatial=>P.center i a+w.1*w.2 a-P.center j a) x
    exact (analyticAt_const.add ((norm_mp_analytic_fst x).mul
      (norm_mp_analytic_snd_coordinate x a))).sub analyticAt_const
  have Q : AnalyticAt ℝ (fun w=>spatialDot (D w) (D w)) x := by
    unfold spatialDot
    exact Finset.analyticAt_fun_sum _ (fun a _=>(Du a).mul (Du a))
  change AnalyticAt ℝ (fun w=>Real.sqrt (spatialDot (D w) (D w))) x
  have pos : 0<spatialDot (D x) (D x) := norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr sep)
  have S := norm_real_analytic_positive_sqrt (spatialDot (D x) (D x)) pos
  have R : AnalyticAt ℝ (Real.sqrt ∘ (fun w=>spatialDot (D w) (D w))) x :=
    AnalyticAt.comp (g:=Real.sqrt) (f:=fun w:ℝ×Spatial=>spatialDot (D w) (D w)) (x:=x) S Q
  exact R

theorem actualMPRegularSignedFactor_analyticAt
    (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial)
    (sep : ∀j:Fin k,j≠i→P.actualMPBlowupPosition i x.1 x.2≠P.center j) :
    AnalyticAt ℝ (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2) x := by
  let term := fun j:Fin k=>fun y:ℝ×Spatial=>if j=i then 0 else
    let A := P.actualMPRegularCenterRadius i j y.1 y.2
    let B := P.actualMPRegularBaseRadius i j
    let d := P.center i-P.center j
    (-P.mass j*(2*spatialDot d y.2+y.1*spatialDot y.2 y.2)/(A*B*(A+B)))
  have T (j : Fin k) : AnalyticAt ℝ (term j) x := by
    by_cases ij : j=i
    · simpa only [term,ij,ite_true] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ×Spatial=>(0:ℝ)) x)
    · let A := fun y:ℝ×Spatial=>P.actualMPRegularCenterRadius i j y.1 y.2
      let B := P.actualMPRegularBaseRadius i j
      let d := P.center i-P.center j
      have hA := P.actualMPRegularCenterRadius_analyticAt i j x (sep j ij)
      have B0 : 0<B := P.actualMPRegularBaseRadius_pos i j (Ne.symm ij)
      have A0 : 0<A x := Real.sqrt_pos.2
        (norm_mp_spatial_dot_self_pos _ (sub_ne_zero.mpr (sep j ij)))
      have smoothDot₁ : AnalyticAt ℝ (fun y:ℝ×Spatial=>spatialDot d y.2) x := by
        unfold spatialDot
        refine Finset.analyticAt_fun_sum _ (fun a _=>?_ )
        exact analyticAt_const.mul (norm_mp_analytic_snd_coordinate x a)
      have smoothDot₂ : AnalyticAt ℝ (fun y:ℝ×Spatial=>spatialDot y.2 y.2) x := by
        unfold spatialDot
        refine Finset.analyticAt_fun_sum _ (fun a _=>?_)
        exact (norm_mp_analytic_snd_coordinate x a).mul (norm_mp_analytic_snd_coordinate x a)
      have time := norm_mp_analytic_fst x
      have num : AnalyticAt ℝ (fun y:ℝ×Spatial=>
          -P.mass j*(2*spatialDot d y.2+y.1*spatialDot y.2 y.2)) x :=
        analyticAt_const.mul ((analyticAt_const.mul smoothDot₁).add (time.mul smoothDot₂))
      have den : AnalyticAt ℝ (fun y=>A y*B*(A y+B)) x :=
        (hA.mul analyticAt_const).mul (hA.add analyticAt_const)
      simp only [term,ij,ite_false]
      change AnalyticAt ℝ (fun y:ℝ×Spatial=>
        (-P.mass j*(2*spatialDot d y.2+y.1*spatialDot y.2 y.2))/(A y*B*(A y+B))) x
      exact num.div den (mul_pos (mul_pos A0 B0) (add_pos A0 B0)).ne'
  change AnalyticAt ℝ (fun y=>∑j:Fin k,term j y) x
  exact Finset.analyticAt_fun_sum _ (fun j _=>T j)

theorem actualMPRegularSignedFactor_at_horizon_analytic
    (P : MPCenters k) (i : Fin k) (n : Spatial) :
    AnalyticAt ℝ (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2) (0,n) := by
  apply P.actualMPRegularSignedFactor_analyticAt
  intro j hj
  have h : P.center i≠P.center j := fun q=>hj (P.distinct q).symm
  simpa only [actualMPBlowupPosition,zero_smul,add_zero] using h

end MPCenters
end
end EMClassification
#print axioms EMClassification.norm_real_analytic_positive_sqrt
#print axioms EMClassification.MPCenters.actualMPRegularSignedFactor_at_horizon_analytic

