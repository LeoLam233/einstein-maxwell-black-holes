import RAY_ACTUAL_PAST_TIME_JET

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem beam_written_past_direction {p : M} {s : ℝ}
    {F : ℝ × ℝ → GeodesicState} {V : ℝ → M × SpaceTimeModel}
    (hs : 0 < s)
    (hf : ∀ᶠ b in 𝓝 (s,(0:ℝ)), (F b).1 ∈ (extChartAt STModel p).target ∧
      H.Flight b.1 (phaseOut p (F b)) (V b.2))
    (hd : ∀ᶠ u in 𝓝 (0:ℝ), DifferentiableAt ℝ F (s,u)) :
    ∀ᶠ u in 𝓝 (0:ℝ),
      fderiv ℝ (Prod.fst ∘ F) (s,u) (1,0) = -(F (s,u)).2 := by
  rw [nhds_prod_eq] at hf
  obtain ⟨U,hU,W,hW,hsub⟩ := Filter.mem_prod_iff.mp hf
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU
  let L := s + δ/2
  have hL : s < L := by dsimp [L]; linarith only [hδ]
  have hLU : L ∈ U := hδU (by
    change dist L s < δ
    rw [Real.dist_eq]
    dsimp [L]
    rw [show s+δ/2-s = δ/2 by ring,abs_of_pos (half_pos hδ)]
    linarith only [hδ])
  filter_upwards [hW,hd] with u hu hdu
  have hfull := (hsub (show (L,u) ∈ U ×ˢ W from ⟨hLU,hu⟩)).2
  have hf' : ∀ᶠ t in 𝓝 s, (F (t,u)).1 ∈ (extChartAt STModel p).target ∧
      H.Flight t (phaseOut p (F (t,u))) (V u) :=
    Filter.Eventually.mono (show ∀ᶠ t in 𝓝 s, t ∈ U from hU) (fun t ht => hsub ⟨ht,hu⟩)
  have hjet := (pastTime_written_jet hs hL hfull hf').fst
  change HasDerivAt (fun t => (F (t,u)).1) (-(F (s,u)).2) s at hjet
  have ha : HasDerivAt (fun t : ℝ => (t,u)) ((1:ℝ),(0:ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  have hb := (hdu.fst.hasFDerivAt.comp_hasDerivAt_of_eq s ha rfl)
  exact hb.unique hjet

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.beam_written_past_direction

