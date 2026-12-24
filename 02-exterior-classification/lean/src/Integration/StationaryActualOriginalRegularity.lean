import integration_tod3.StationaryActualTimeChartBasis
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Smoothness is recovered from the actual potential derivatives,
not inserted as a second independent premise at the original
Ernst/Maxwell port. The native written Hodge slots are also smooth. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_chart_scalar_smooth_from_partial
    (a : SpaceTimeModel→ℝ) (V : Set SpaceTimeModel) (hV : IsOpen V)
    (hD : ∀ x∈V,DifferentiableAt ℝ a x)
    (hP : ∀ i,ContDiffOn ℝ ∞ (fun x=>chartPartial a x i) V) :
    ContDiffOn ℝ ∞ a V := by
  have h (u : SpaceTimeModel) : ContDiffOn ℝ ∞ (fun x=>fderivWithin ℝ a V x u) V := by
    have eq : Set.EqOn (fun x=>fderivWithin ℝ a V x u)
        (fun x=>∑ i,u i*chartPartial a x i) V := by
      intro x hx
      change fderivWithin ℝ a V x u=∑ i,u i*chartPartial a x i
      rw [fderivWithin_eq_fderiv (hV.uniqueDiffWithinAt hx) (hD x hx)]
      calc
        _ = fderiv ℝ a x (∑ i,u i • eAxis i) :=
          congrArg (fderiv ℝ a x) (sum_smul_eAxis u).symm
        _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,chartPartial]
    exact (actual_contDiffOn_finite_chartSum Finset.univ V _
      (fun i _=>contDiffOn_const.mul (hP i))).congr eq
  have full := contDiffOn_succ_of_fderiv_apply (n:=∞)
    (fun x hx=>(hD x hx).differentiableWithinAt) (fun e=>False.elim (by simp at e)) h
  simpa only [ENat.coe_top_add_one] using full

theorem actual_chart_hodge_smooth_slots
    (g F : Cov2) (V : Set SpaceTimeModel)
    (hg : ∀ a b,ContDiffOn ℝ ∞ (fun x=>g x a b) V)
    (hF : ∀ a b,ContDiffOn ℝ ∞ (fun x=>F x a b) V)
    (neg : ∀ x∈V,(g x).det<0) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>hodgeTwo g F x a b) V := by
  have hD := actualMatrix_det_contDiffOn V g hg
  have sq : ContDiffOn ℝ ∞ (fun x=>Real.sqrt (-(g x).det)) V :=
    hD.neg.sqrt (fun x hx=>neg_ne_zero.mpr (neg x hx).ne)
  have s0 : ContDiffOn ℝ ∞ (fun x=>Real.sqrt (-(g x).det)/2) V := by
    simpa only [div_eq_mul_inv] using sq.mul (contDiffOn_const (c:=((2:ℝ)⁻¹)))
  have Ig (a b : Ix4) : ContDiffOn ℝ ∞ (fun x=>((g x)⁻¹ : Mat) a b) V :=
    actualMatrix_inverse_coefficient_contDiffOn V g hg (fun x hx=>(neg x hx).ne) a b
  have raise (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>raiseTwo g F x i j) V := by
    unfold raiseTwo
    exact actual_contDiffOn_finite_chartSum Finset.univ V _ (fun k _=>
      actual_contDiffOn_finite_chartSum Finset.univ V _ (fun l _=>
        ((Ig i k).mul (Ig j l)).mul (hF k l)))
  unfold hodgeTwo
  exact s0.mul (actual_contDiffOn_finite_chartSum Finset.univ V _ (fun i _=>
    actual_contDiffOn_finite_chartSum Finset.univ V _ (fun j _=>
      contDiffOn_const.mul (raise i j))))

#print axioms actual_chart_scalar_smooth_from_partial
#print axioms actual_chart_hodge_smooth_slots
end
end EMClassification.Tod3.ChartCovariance

