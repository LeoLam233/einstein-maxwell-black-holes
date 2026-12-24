import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Basic

open Set Filter Metric
open scoped Topology
namespace EMClassification

/-- A finite written break set is absent on a sufficiently short
    terminal left interval. Therefore the length estimate needs only
    one genuine differentiable piece and one ambient chart. -/
theorem horizon_actual_piecewise_terminal_avoids_junctions
    (K : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ t ∈ Ioo c b, t ∉ K := by
  classical
  let J : Set ℝ := ↑(K.erase b)
  have hJ : IsClosed J := (K.erase b).finite_toSet.isClosed
  have hb : b ∈ Jᶜ := by simp [J]
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hJ.isOpen_compl.mem_nhds hb)
  let d := min (δ/2) ((b-a)/2)
  have hd : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hdδ : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hda : d < b-a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
  refine ⟨b-d,⟨by linarith,by linarith⟩,?_⟩
  intro t ht htK
  have hM : t ∈ ball b δ := by
    change dist t b < δ
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1]
  exact hB hM (Finset.mem_erase.mpr ⟨ht.2.ne,htK⟩)

end EMClassification
#print axioms EMClassification.horizon_actual_piecewise_terminal_avoids_junctions