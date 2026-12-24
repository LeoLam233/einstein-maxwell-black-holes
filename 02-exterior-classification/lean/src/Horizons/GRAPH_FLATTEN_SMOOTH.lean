import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

def horizon_graph_flatten (b : SpaceModel → ℝ) (hb : Continuous b) :
    (ℝ × SpaceModel) ≃ₜ (ℝ × SpaceModel) where
  toFun p := (p.1-b p.2,p.2)
  invFun q := (q.1+b q.2,q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := (continuous_fst.sub (hb.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add (hb.comp continuous_snd)).prodMk continuous_snd

theorem horizon_graph_flatten_lower (b : SpaceModel → ℝ) (hb : Continuous b) :
    (horizon_graph_flatten b hb) ⁻¹' {q : ℝ × SpaceModel | q.1 < 0} =
      {p : ℝ × SpaceModel | p.1 < b p.2} := by
  ext p
  change p.1-b p.2 < 0 ↔ p.1 < b p.2
  exact sub_neg

theorem horizon_graph_flatten_smooth_on (b : SpaceModel → ℝ) (hb : Continuous b)
    {O : Set SpaceModel} (hs : ContDiffOn ℝ ∞ b O) :
    ContDiffOn ℝ ∞ (horizon_graph_flatten b hb) (Prod.snd ⁻¹' O) ∧
    ContDiffOn ℝ ∞ (horizon_graph_flatten b hb).symm (Prod.snd ⁻¹' O) := by
  have h := hs.comp contDiff_snd.contDiffOn
    (fun (_ : ℝ × SpaceModel) hx => hx)
  exact ⟨(contDiff_fst.contDiffOn.sub h).prodMk contDiff_snd.contDiffOn,
    (contDiff_fst.contDiffOn.add h).prodMk contDiff_snd.contDiffOn⟩

end
end EMClassification
#print axioms EMClassification.horizon_graph_flatten_smooth_on
