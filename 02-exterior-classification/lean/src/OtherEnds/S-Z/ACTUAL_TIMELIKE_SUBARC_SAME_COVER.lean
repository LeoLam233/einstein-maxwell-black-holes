import TOD6_OTHER_END_ACTUAL_TIMELIKE_VARIATION_SUBARC_CHRONOLOGY_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput.NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}
  {x y : actualPathClassCover o}

/-- The whole written variation lifts continuously through its
actual normal station. A strict subarc joins the exact lifted
sample values, including both sides of a physical patch crossing. -/
theorem other_end_actual_written_timelike_subarc_same_cover
    (L : H.NormalLeg o x y) (f g : ℝ → SpaceTimeModel)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ L.D.O ∧ ChartTimelike L.D.G L.D.V (f t) (g t))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    H.coverStrict o (L.D.lift (f l)) (L.D.lift (f r)) := by
  let a := fun u : ℝ => l + (r-l)*u
  let F := f ∘ a
  let G := fun t => (r-l) • g (a t)
  have hct (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a t ∈ Icc (0:ℝ) 1 := by
    have hp : 0 ≤ r-l := sub_nonneg.mpr hlr.le
    have h₁ : 0 ≤ (r-l)*t := mul_nonneg hp ht.1
    have h₂ := mul_le_mul_of_nonneg_left ht.2 hp
    dsimp [a]
    constructor <;> linarith
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    have ha : HasDerivAt a (r-l) t := by
      simpa [a] using (((hasDerivAt_id t).const_mul (r-l)).const_add l)
    exact (hd _ (hct t ht)).scomp t ha
  have hO : MapsTo F (Icc (0:ℝ) 1) L.D.O := fun t ht => (h _ (hct t ht)).1
  have hm : MapsTo F (Icc (0:ℝ) 1) L.D.chart.target := fun t ht => L.D.sub (hO ht)
  have hc : ContinuousOn F (Icc (0:ℝ) 1) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  apply Relation.TransGen.single
  refine ⟨L.D.chart.symm ∘ F,L.D.lift ∘ F,?_,?_,L.D.cont.comp hc hO,?_,
    (continuousOn_extChartAt_symm L.D.center).comp hc hm,?_⟩
  · simp [F,a]
  · simp [F,a]
  · exact fun t ht => (L.D.project _ (hO ht)).symm
  · intro t ht
    have hT := Ioo_subset_Icc_self ht
    obtain ⟨hd',hv⟩ := inverseChart_velocity L.D.center (hF t hT) (hm hT)
    refine ⟨hd',?_⟩
    rw [hv]
    exact (chartTimelike_iff H.g H.timeDirection L.D.center _ (hm hT) _).mp
      ((h _ (hct t hT)).2.scale (sub_pos.mpr hlr))

end ClassificationInput.NormalLeg
end
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.other_end_actual_written_timelike_subarc_same_cover