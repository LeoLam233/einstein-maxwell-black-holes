import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter
open scoped Topology
namespace EMClassification

/-- Extend a physical orbit readout only outside a compact interior
    interval, leaving each germ, and hence every actual derivative,
    unchanged at all times used by the argument. -/
theorem horizon_actually_same_germ_continuous_clamp
    {E : Type*} [TopologicalSpace E] (f : ℝ → E)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc a b) ∧
      ∀ t ∈ Ioo a b, g =ᶠ[𝓝 t] f := by
  let F : Icc a b → E := fun t => f t.val
  let g := IccExtend hab F
  have hCont : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hf)
  have he : EqOn g f (Icc a b) := by
    intro t ht
    exact IccExtend_of_mem hab F ht
  exact ⟨g,hCont,he,fun t ht =>
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (fun s hs => he (Ioo_subset_Icc_self hs))⟩

end EMClassification
#print axioms EMClassification.horizon_actually_same_germ_continuous_clamp