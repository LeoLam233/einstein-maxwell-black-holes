import RAY_ACTUAL_FLIGHT_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
    {c d : ℝ → M × SpaceTimeModel} {s t a b : ℝ} {u v w : M × SpaceTimeModel}

variable {D : Set M}

def FlightIn (H : ClassificationInput (M:=M) (S:=S)) (D : Set M) (s : ℝ)
    (u v : M × SpaceTimeModel) : Prop :=
  0 ≤ s ∧ ∃ c : ℝ → M × SpaceTimeModel, c 0 = u ∧ c s = v ∧
    (∀ t ∈ Icc (0:ℝ) s, H.GeoAt c t) ∧ MapsTo (Prod.fst ∘ c) (Icc (0:ℝ) s) D

theorem FlightIn.forget (h : H.FlightIn D s u v) : H.Flight s u v := by
  obtain ⟨hs,c,h₀,h₁,hc,_⟩ := h
  exact ⟨hs,c,h₀,h₁,hc⟩

theorem FlightIn.end_mem (h : H.FlightIn D s u v) : u.1 ∈ D ∧ v.1 ∈ D := by
  obtain ⟨hs,c,ha,hb,_,hD⟩ := h
  exact ⟨ha ▸ hD (left_mem_Icc.mpr hs),hb ▸ hD (right_mem_Icc.mpr hs)⟩

theorem FlightIn.comp (h : H.FlightIn D s u v) (g : H.FlightIn D t v w) :
    H.FlightIn D (s+t) u w := by
  obtain ⟨hs,c,ha,hb,hc,hcD⟩ := h
  obtain ⟨ht,d,ha',hb',hd,hdD⟩ := g
  let q := fun r => d (r + -s)
  have he : c s = q s := by rw [hb,show q s = d 0 by unfold q;rw [add_neg_cancel],ha']
  have hq (r : ℝ) (hr : r ∈ Icc s (s+t)) : H.GeoAt q r :=
    GeoAt.shift (hd _ ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  let f := fun r => if r ≤ s then c r else q r
  have hL (r) (hr : r ≤ s) : f r = c r := ite_eq_left hr
  have hR (r) (hr : s ≤ r) : f r = q r := by
    rcases eq_or_lt_of_le hr with h | h
    · subst r;exact (hL s le_rfl).trans he
    exact ite_eq_right (not_le.mpr h)
  refine ⟨add_nonneg hs ht,f,(hL 0 hs).trans ha,?_,?_,?_⟩
  · rw [hR _ (le_add_of_nonneg_right ht)]
    unfold q
    rw [show s+t + -s = t by ring,hb']
  · intro r hr
    rcases lt_trichotomy r s with h|h|h
    · apply (hc r ⟨hr.1,h.le⟩).congr
      filter_upwards [gt_mem_nhds h] with a ha
      exact hL a (le_of_lt ha)
    · subst r
      exact (hc s (right_mem_Icc.mpr hs)).join (hq s ⟨le_rfl,le_add_of_nonneg_right ht⟩) he
    apply (hq r ⟨h.le,hr.2⟩).congr
    filter_upwards [lt_mem_nhds h] with a ha
    exact hR a (le_of_lt ha)

  · intro r hr
    change (f r).1 ∈ D
    by_cases h : r ≤ s
    · rw [hL r h]
      exact hcD ⟨hr.1,h⟩
    · rw [hR r (le_of_not_ge h)]
      exact hdD ⟨by linarith only [h],by linarith only [hr.2]⟩

theorem subFlightIn_suffix (hc : ∀ r ∈ Icc (0:ℝ) s, H.GeoAt c r)
    (hD : MapsTo (Prod.fst ∘ c) (Icc (0:ℝ) s) D)
    (ht : t ∈ Icc (0:ℝ) s) : H.FlightIn D (s-t) (c t) (c s) := by
  let q := fun r : ℝ => c (r+t)
  have hI (r : ℝ) (hr : r ∈ Icc (0:ℝ) (s-t)) : r+t ∈ Icc (0:ℝ) s :=
    ⟨add_nonneg hr.1 ht.1, by linarith only [hr.2]⟩
  refine ⟨sub_nonneg.mpr ht.2,q,?_,?_,fun r hr => GeoAt.shift (hc _ (hI r hr)),
    fun r hr => hD (hI r hr)⟩
  · change c (0+t) = _
    rw [zero_add]
  · change c (s-t+t) = _
    rw [sub_add_cancel]

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.FlightIn.forget
#print axioms EMClassification.ClassificationInput.FlightIn.end_mem
#print axioms EMClassification.ClassificationInput.FlightIn.comp
#print axioms EMClassification.ClassificationInput.subFlightIn_suffix
