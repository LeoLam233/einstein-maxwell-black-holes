import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Written jets depend continuously on the *same* compact state
and on the autonomous transport field, not on a chart choice
differentiated along the full complete orbit. -/
theorem horizon_actual_autonomous_tube_first_jet
    (F₀ : P × E → F) (X : P → P) (p : ℝ → P)
    (s : ℝ) (b v : E) (u : ℝ)
    (hp : HasDerivAt p (X (p s)) s) (hF : DifferentiableAt ℝ F₀ (p s,b)) :
    HasDerivAt (fun t : ℝ => F₀ (p (s+t*u),b+t • v))
      (fderiv ℝ F₀ (p s,b) (u • X (p s),v)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => s+t*u) u 0 := by
    simpa only [id_eq,one_smul,smul_eq_mul,one_mul] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add s)
  have hp' : HasDerivAt (fun t : ℝ => p (s+t*u)) (u • X (p s)) 0 := by
    have hh : HasDerivAt p (X (p s)) (s+0*u) := by simpa using hp
    simpa only [Function.comp_def] using hh.scomp 0 ht
  have hb : HasDerivAt (fun t : ℝ => b+t • v) v 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add b)
  have hPair : HasDerivAt (fun t : ℝ => (p (s+t*u),b+t • v)) (u • X (p s),v) 0 := hp'.prodMk hb
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPair (by simp)
  simpa only [Function.comp_def] using h

theorem horizon_actual_autonomous_tube_first_jet_continuousOn
    (F₀ : P × E → F) (X : P → P) (C : Set (P × E))
    (hF : ContinuousOn (fderiv ℝ F₀) C) (hX : ContinuousOn X (Prod.fst '' C))
    (u : ℝ) (v : E) :
    ContinuousOn (fun q : P × E => fderiv ℝ F₀ q (u • X q.1,v)) C := by
  have hX' := hX.comp continuous_fst.continuousOn (fun q hq => ⟨q,hq,rfl⟩)
  exact hF.clm_apply ((continuousOn_const.smul hX').prodMk continuousOn_const)

end
end EMClassification
#print axioms EMClassification.horizon_actual_autonomous_tube_first_jet
#print axioms EMClassification.horizon_actual_autonomous_tube_first_jet_continuousOn
