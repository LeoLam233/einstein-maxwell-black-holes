import NULL_AREA_TRUE_HORIZONTAL_LINE
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The true graph height can be extended out of the box without
changing any graph value on the base. The extension is globally
Lipschitz so all horizontal graph slopes have a common measurable
representative and agree with the real line derivative a.e. -/
theorem nullArea_graph_extension {U : Set SpaceModel} {b : U → ℝ} {K : NNReal}
    (h : LipschitzWith K b) :
    ∃ H : SpaceModel → ℝ, LipschitzWith K H ∧ (∀ x : U, H x.val = b x) ∧
      (∀ᵐ x : SpaceModel, DifferentiableAt ℝ H x) ∧
      (∀ i : Fin 3, Measurable (fun x => fderiv ℝ H x (nullAreaWrittenAxis i))) := by
  classical
  let b₀ : SpaceModel → ℝ := fun x => if hx : x ∈ U then b ⟨x,hx⟩ else 0
  have h₀ : LipschitzOnWith K b₀ U := by
    intro x hx y hy
    have hxy := h ⟨x,hx⟩ ⟨y,hy⟩
    change edist (b ⟨x,hx⟩) (b ⟨y,hy⟩) ≤ (K : ENNReal) * edist x y at hxy
    simpa only [b₀,dite_eq_left hx,dite_eq_left hy] using hxy
  obtain ⟨H,hH,hEq⟩ := h₀.extend_real
  refine ⟨H,hH,fun x => ?_,hH.ae_differentiableAt,fun i => ?_⟩
  · simpa only [b₀,dite_eq_left x.property] using (hEq x.property).symm
  · exact measurable_fderiv_apply_const ℝ H (nullAreaWrittenAxis i)

theorem nullArea_graph_fderiv_read_line {H : SpaceModel → ℝ} {x : SpaceModel}
    (hH : DifferentiableAt ℝ H x) (i : Fin 3) :
    deriv (H ∘ nullAreaHorizontalLine x i) 0 = fderiv ℝ H x (nullAreaWrittenAxis i) := by
  have hL : HasDerivAt (nullAreaHorizontalLine x i) (nullAreaWrittenAxis i) 0 := by
    change HasDerivAt (fun t : ℝ => x+t • nullAreaWrittenAxis i) (nullAreaWrittenAxis i) 0
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (nullAreaWrittenAxis i)).const_add x)
  have h0 : nullAreaHorizontalLine x i 0 = x := by simp [nullAreaHorizontalLine]
  exact (hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h0.symm).deriv

end
end EMClassification
#print axioms EMClassification.nullArea_graph_extension
#print axioms EMClassification.nullArea_graph_fderiv_read_line
