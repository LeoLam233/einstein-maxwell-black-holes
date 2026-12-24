import RAY_ACTUAL_REVERSE_TIME_FLIGHT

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

theorem subFlight_suffix {L t : ℝ} {c : ℝ → M × SpaceTimeModel}
    (h : ∀ r ∈ Icc (0:ℝ) L, H.GeoAt c r) (ht : t ∈ Icc (0:ℝ) L) :
    H.Flight (L-t) (c t) (c L) := by
  refine ⟨sub_nonneg.mpr ht.2,fun r => c (r+t),?_,?_,?_⟩
  · change c (0+t) = c t; rw [zero_add]
  · change c ((L-t)+t) = c L; rw [sub_add_cancel]
  · intro r hr
    exact GeoAt.shift (h _ ⟨add_nonneg hr.1 ht.1,by linarith [hr.2]⟩)

/-- If each nearby phase is the endpoint of a backward flight from the
same terminal state, it varies in time along that very geodesic. -/
theorem pastTime_written_jet {p : M} {s L : ℝ} {F : ℝ → GeodesicState}
    {u v : M × SpaceTimeModel} (hs : 0 < s) (hL : s < L) (hf : H.Flight L u v)
    (hF : ∀ᶠ t in 𝓝 s, (F t).1 ∈ (extChartAt STModel p).target ∧
      H.Flight t (phaseOut p (F t)) v) :
    HasDerivAt F (-(geodesicField (coordTensor H.g p) (F s))) s := by
  obtain ⟨_,c,_,hcv,hgeo⟩ := hf
  have hI : ∀ᶠ t in 𝓝 s, t ∈ Ioo (0:ℝ) L :=
    isOpen_Ioo.eventually_mem ⟨hs,hL⟩
  have hEq : F =ᶠ[𝓝 s] fun t => phaseIn p (c (L-t)) := by
    filter_upwards [hI,hF] with t ht hb
    have hmem : L-t ∈ Icc (0:ℝ) L := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
    have hsub := subFlight_suffix hgeo hmem
    rw [sub_sub_cancel,hcv] at hsub
    have he := hb.2.left hsub
    rw [← he,phaseIn_out _ hb.1]
  have hpt : (c (L-s)).1 ∈ (extChartAt STModel p).source := by
    have hmem : L-s ∈ Icc (0:ℝ) L := ⟨sub_nonneg.mpr hL.le,sub_le_self _ hs.le⟩
    have hsub := subFlight_suffix hgeo hmem
    rw [sub_sub_cancel,hcv] at hsub
    have he := hF.self_of_nhds.2.left hsub
    rw [← he]
    exact (extChartAt STModel p).map_target hF.self_of_nhds.1
  have hd := (hgeo (L-s) ⟨sub_nonneg.mpr hL.le,sub_le_self _ hs.le⟩).read p hpt
  have hflip : HasDerivAt (fun t : ℝ => L-t) (-1:ℝ) s :=
    (hasDerivAt_id' s).const_sub L
  have he : phaseIn p (c (L-s)) = F s := hEq.eq_of_nhds.symm
  have hh := hd.scomp s hflip
  change HasDerivAt (fun t => phaseIn p (c (L-t)))
    ((-1:ℝ) • geodesicField (coordTensor H.g p) (phaseIn p (c (L-s)))) s at hh
  rw [he,neg_one_smul] at hh
  exact hh.congr_of_eventuallyEq hEq

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.subFlight_suffix
#print axioms EMClassification.ClassificationInput.pastTime_written_jet
