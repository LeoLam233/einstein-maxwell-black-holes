import TOD2_NORM_GAUSS_PULL_R5
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exterior differentiation commutes with pullback by the actual
section even though its dimension differs from the spacetime chart.
There is no inverse Jacobian or extendible graph hypothesis. -/
namespace EMClassification.Tod4
open Filter Function
open scoped Topology ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev SectionCovector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] ℝ

def sectionExteriorAt (a : SectionCovector E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ a x - (fderiv ℝ a x).flip

def sectionPullOne (P : E → F) (a : SectionCovector F) : SectionCovector E :=
  fun y => (a (P y)).comp (fderiv ℝ P y)

theorem sectionExteriorOne_pull (P : E → F) (a : SectionCovector F) (x u v : E)
    (hP : ContDiffAt ℝ 2 P x) (hA : DifferentiableAt ℝ a (P x)) :
    sectionExteriorAt (sectionPullOne P a) x u v =
      sectionExteriorAt a (P x) (fderiv ℝ P x u) (fderiv ℝ P x v) := by
  let DP := fderiv ℝ P
  let DDP := fderiv ℝ DP x
  have hDP := (hP.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have hPx := hP.differentiableAt (by decide)
  have hComp : DifferentiableAt ℝ (a ∘ P) x := hA.comp x hPx
  have hF (v : E) : DifferentiableAt ℝ (fun y => DP y v) x :=
    (ContinuousLinearMap.apply ℝ F v).differentiableAt.comp x hDP
  have hD (u v : E) :
      fderiv ℝ (fun y => sectionPullOne P a y v) x u =
        (fderiv ℝ a (P x) (DP x u)) (DP x v) + a (P x) (DDP u v) := by
    let l := normCutLine x u
    have hl0 : l 0 = x := by simp [l,normCutLine]
    have h₁ : HasDerivAt ((a ∘ P) ∘ l) (fderiv ℝ a (P x) (DP x u)) 0 := by
      have hd := norm_cut_line_derivative (a ∘ P) (A:=u) hComp
      rw [(hA.hasFDerivAt.comp x hPx.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply] at hd
      exact hd
    have h₂ : HasDerivAt ((fun y => DP y v) ∘ l) (DDP u v) 0 := by
      have hd := norm_cut_line_derivative (fun y => DP y v) (A:=u) (hF v)
      change HasDerivAt _ (fderiv ℝ ((ContinuousLinearMap.apply ℝ F v) ∘ DP) x u) _ at hd
      rw [((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hDP.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply] at hd
      exact hd
    have hq : DifferentiableAt ℝ (fun y => sectionPullOne P a y v) x := hComp.clm_apply (hF v)
    have h₃ : HasDerivAt ((fun y => sectionPullOne P a y v) ∘ l)
        ((fderiv ℝ a (P x) (DP x u)) (DP x v) + a (P x) (DDP u v)) 0 := by
      simpa only [hl0,Function.comp_def,sectionPullOne,ContinuousLinearMap.comp_apply] using h₁.clm_apply h₂
    exact (norm_cut_line_derivative (fun y => sectionPullOne P a y v) (A:=u) hq).unique h₃
  have hJet : DifferentiableAt ℝ (sectionPullOne P a) x := by
    change DifferentiableAt ℝ (fun y => (a (P y)).comp (DP y)) x
    exact hComp.clm_comp hDP
  have hRead (u v : E) : (fderiv ℝ (sectionPullOne P a) x u) v =
      fderiv ℝ (fun y => sectionPullOne P a y v) x u := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hJet.hasFDerivAt
    exact (congrArg (fun D : E →L[ℝ] ℝ => D u) h.fderiv).symm
  have hSym : DDP u v = DDP v u := (hP.isSymmSndFDerivAt (by simp)) u v
  change (fderiv ℝ (sectionPullOne P a) x u) v - (fderiv ℝ (sectionPullOne P a) x v) u =
    (fderiv ℝ a (P x) (DP x u)) (DP x v) - (fderiv ℝ a (P x) (DP x v)) (DP x u)
  rw [hRead u v,hRead v u,hD u v,hD v u,hSym]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.sectionExteriorOne_pull
