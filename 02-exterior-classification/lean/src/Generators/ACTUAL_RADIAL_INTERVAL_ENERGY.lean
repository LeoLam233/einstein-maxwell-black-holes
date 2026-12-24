import GEODESIC_ACTUAL_NORMAL_ENERGY

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Along a single physically written segment the true null square
is constant on the whole actual interval, even with non-unit time. -/
theorem TrueGeodesicArc.energy_eq_on_original_interval
    {G : Cov2} {O : Set SpaceTimeModel} {q : ℝ → GeodesicState} {l r : ℝ}
    (hq : TrueGeodesicArc G O q (Icc l r)) (hG : RegularWrittenMetric G O)
    {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    chartB G (q a).1 (q a).2 (q a).2 = chartB G (q b).1 (q b).2 (q b).2 := by
  let F := fun t => chartB G (q t).1 (q t).2 (q t).2
  have hF (s : ℝ) (hs : s ∈ Icc l r) : HasDerivAt F 0 s := hq.energy_jet hG hs
  have hAux {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a < b) :
      F a = F b := by
    have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope F hab
      (fun s hs => (hF s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hF s (hsub ⟨hs.1.le,hs.2.le⟩)).differentiableAt.differentiableWithinAt)
    rw [(hF t (hsub ⟨ht.1.le,ht.2.le⟩)).deriv] at h
    have he : F b - F a = 0 :=
      (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    exact (sub_eq_zero.mp he).symm
  rcases lt_trichotomy a b with h|h|h
  · exact hAux ha hb h
  · exact congrArg F h
  · exact (hAux hb ha h).symm

end
end EMClassification
#print axioms EMClassification.TrueGeodesicArc.energy_eq_on_original_interval