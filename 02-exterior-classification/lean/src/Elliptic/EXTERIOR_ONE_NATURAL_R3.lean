import TOD4_KOMAR_ACTUAL_TWO_R2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exterior derivative of an actual covector in overlapping charts.
The second derivative of the actual transition cancels, rather than
assuming a chart-independent coordinate differentiation operator. -/
namespace EMClassification.Tod4
open Filter Function
open scoped Topology ContDiff
noncomputable section

abbrev ChartOne := SpaceTimeModel → SpaceTimeModel →L[ℝ] ℝ

def exteriorOneAt (a : ChartOne) (x : SpaceTimeModel) :
    SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ :=
  fderiv ℝ a x - (fderiv ℝ a x).flip

def pullChartOne (P : SpaceTimeModel → SpaceTimeModel) (a : ChartOne) : ChartOne :=
  fun y => (a (P y)).comp (fderiv ℝ P y)

theorem exteriorOneAt_axis (a : ChartOne) (x : SpaceTimeModel)
    (hA : DifferentiableAt ℝ a x) (i j : Ix4) :
    exteriorOneAt a x (eAxis i) (eAxis j) =
      dOne (fun y k => a y (eAxis k)) x i j := by
  have hd (u v : SpaceTimeModel) : (fderiv ℝ a x u) v =
      fderiv ℝ (fun y => a y v) x u := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hA.hasFDerivAt
    exact (congrArg (fun D : SpaceTimeModel →L[ℝ] ℝ => D u) h.fderiv).symm
  change (fderiv ℝ a x (eAxis i)) (eAxis j) -
    (fderiv ℝ a x (eAxis j)) (eAxis i) = _
  rw [hd,hd]
  rfl

theorem exteriorOneAt_of_germ (a b : ChartOne) (x : SpaceTimeModel)
    (h : a =ᶠ[𝓝 x] b) :
    exteriorOneAt a x = exteriorOneAt b x := by
  unfold exteriorOneAt
  rw [h.fderiv_eq]

theorem exteriorOneAt_pull (P : SpaceTimeModel → SpaceTimeModel)
    (a : ChartOne) (x u v : SpaceTimeModel)
    (hP : ContDiffAt ℝ 2 P x) (hA : DifferentiableAt ℝ a (P x)) :
    exteriorOneAt (pullChartOne P a) x u v =
      exteriorOneAt a (P x) (fderiv ℝ P x u) (fderiv ℝ P x v) := by
  let C := SpaceTimeModel
  let DP := fderiv ℝ P
  let DDP := fderiv ℝ DP x
  have hDP := (hP.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have hPx := hP.differentiableAt (by decide)
  have hComp : DifferentiableAt ℝ (a ∘ P) x := hA.comp x hPx
  have hF (v : C) : DifferentiableAt ℝ (fun y => DP y v) x :=
    (ContinuousLinearMap.apply ℝ C v).differentiableAt.comp x hDP
  have hD (u v : C) :
      fderiv ℝ (fun y => pullChartOne P a y v) x u =
        (fderiv ℝ a (P x) (DP x u)) (DP x v) + a (P x) (DDP u v) := by
    let l := normChartLine x u
    have hl0 : l 0 = x := by simp [l,normChartLine]
    have h₁ : HasDerivAt ((a ∘ P) ∘ l) (fderiv ℝ a (P x) (DP x u)) 0 := by
      have hd := norm_chart_line_differentiates (a ∘ P) u hComp
      rw [(hA.hasFDerivAt.comp x hPx.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply] at hd
      exact hd
    have h₂ : HasDerivAt ((fun y => DP y v) ∘ l) (DDP u v) 0 := by
      have hd := norm_chart_line_differentiates (fun y => DP y v) u (hF v)
      change HasDerivAt _ (fderiv ℝ ((ContinuousLinearMap.apply ℝ C v) ∘ DP) x u) _ at hd
      rw [((ContinuousLinearMap.apply ℝ C v).hasFDerivAt.comp x hDP.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply] at hd
      exact hd
    have hq : DifferentiableAt ℝ (fun y => pullChartOne P a y v) x := hComp.clm_apply (hF v)
    have h₃ : HasDerivAt ((fun y => pullChartOne P a y v) ∘ l)
        ((fderiv ℝ a (P x) (DP x u)) (DP x v) + a (P x) (DDP u v)) 0 := by
      simpa only [hl0,Function.comp_def,pullChartOne,ContinuousLinearMap.comp_apply] using h₁.clm_apply h₂
    exact (norm_chart_line_differentiates (fun y => pullChartOne P a y v) u hq).unique h₃
  have hJet : DifferentiableAt ℝ (pullChartOne P a) x := by
    change DifferentiableAt ℝ (fun y => (a (P y)).comp (DP y)) x
    exact hComp.clm_comp hDP
  have hRead (u v : C) : (fderiv ℝ (pullChartOne P a) x u) v =
      fderiv ℝ (fun y => pullChartOne P a y v) x u := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hJet.hasFDerivAt
    exact (congrArg (fun D : C →L[ℝ] ℝ => D u) h.fderiv).symm
  have hSym : DDP u v = DDP v u := (hP.isSymmSndFDerivAt (by simp)) u v
  change (fderiv ℝ (pullChartOne P a) x u) v - (fderiv ℝ (pullChartOne P a) x v) u =
    (fderiv ℝ a (P x) (DP x u)) (DP x v) - (fderiv ℝ a (P x) (DP x v)) (DP x u)
  rw [hRead u v,hRead v u,hD u v,hD v u,hSym]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.exteriorOneAt_axis
#print axioms EMClassification.Tod4.exteriorOneAt_pull