import TOD6_OTHER_END_ACTUAL_EACH_OUTWARD_PREFIX_ENDPOINT_IS_IN_ITS_ORIGINAL_COMPACT_BOUNDED_TIME_ANNULUS
import TOD6_OTHER_END_ACTUAL_COMPACT_LABEL_UNIFORM_LOCAL_RESTART_FORCES_TRUE_LONG_PREFIXES
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- The topological assembly inside the original compact marked collar.
Only the seed and the local uniform chart-window result are left as
interfaces in this assembly lemma; each finite prefix remains an
actual trajectory of the original component. -/
theorem OriginalKIDEndContext.other_end_actual_compact_true_marked_annuli_integrate_local_native_restarts
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ A : ℝ, R≤A →
    ∀ B₀ : OtherEndOriginalCornerSheetRoom Q x₀ s, A<‖B₀.c.x‖ →
    (∃ b>0, ∃ y, OtherEndMarkedCornerPrefix Q x₀ s A B₀.c.x B₀.c.l b y) →
    (∀ D : OtherEndOriginalCornerSheetRoom Q x₀ s, ‖B₀.c.x‖≤‖D.c.x‖ →
      ∃ V : Set (SpaceModel × OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
        IsOpen V ∧ (D.c.x,D.c.l)∈V ∧ ∃ δ>0,
        ∀ b>0, ∀ (c : ℝ→SpaceModel) (l : ℝ→OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)),
          (c b,l b)∈V → 0≤deriv (fun z => ‖c z‖^2) 0 →
          (∀ t∈Icc 0 b, OtherEndOriginalSmallMarkedArcAt Q x₀ s A c l t) →
          ∃ m, OtherEndMarkedCornerPrefix Q x₀ s A (c 0) (l 0) (b+δ) m) →
    ∀ T : ℝ, ∃ b>T, ∃ l, OtherEndMarkedCornerPrefix Q x₀ s A B₀.c.x B₀.c.l b l := by
  obtain ⟨b,hb,hAnn⟩ := Q.other_end_actual_all_original_annular_corner_labels_have_native_rooms_at_their_same_continuous_coordinates s hs
  obtain ⟨e,_,hCap⟩ := Q.other_end_actual_every_bounded_time_prefix_has_endpoint_in_its_physical_label_annulus
  let R := max b e
  have hb' : b≤R := le_max_left _ _
  have he' : e≤R := le_max_right _ _
  have hR := hb.trans hb'
  refine ⟨R,hR,?_⟩
  intro x₀ A hRA B₀ hX hSeed hWindow
  have hRX : R<‖B₀.c.x‖ := hRA.trans_lt hX
  apply other_end_actual_compact_label_local_restart_lengths_force_arbitrarily_long_matched_prefixes
    (OtherEndMarkedCornerPrefix Q x₀ s A B₀.c.x B₀.c.l)
  · exact hSeed
  · intro cap _hCap
    let K := Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ ‖B₀.c.x‖ (‖B₀.c.x‖+2*cap) ∩
      {l | l.point∈Q.raw.HplusClosed ∧ l.point∈Q.raw.HminusClosed}
    obtain ⟨hK,G,hG,hPos⟩ := hAnn x₀ ‖B₀.c.x‖ (‖B₀.c.x‖+2*cap) (hb'.trans_lt hRX)
    have hMem (t : ℝ) (ht : 0<t) (hc : t≤cap) (y) (hp : OtherEndMarkedCornerPrefix Q x₀ s A B₀.c.x B₀.c.l t y) : y∈K :=
      hCap x₀ s A (he'.trans hRA) B₀.c.x B₀.c.l cap t ht hc y hp
    refine ⟨K,hK,hMem,?_⟩
    intro y hy
    obtain ⟨hMin,_,_,D,hDx,hDl⟩ := hPos y hy
    obtain ⟨V,hVo,hV,δ,hδ,hNew⟩ := hWindow D (hDx.symm ▸ hMin)
    rw [hDx,hDl] at hV
    have hG' : ContinuousWithinAt (fun z => (G z,z)) K y :=
      (hG y hy).prodMk continuousWithinAt_id
    have hW : {z | (G z,z)∈V}∈𝓝[K] y := hG' (hVo.mem_nhds hV)
    obtain ⟨U,hU,hSU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
    obtain ⟨U',hS',hUo,hUy⟩ := _root_.mem_nhds_iff.mp hU
    refine ⟨U',hUo,hUy,δ,hδ,?_⟩
    intro t ht hCap' z hz hPre
    have hzK := hMem t ht hCap' z hPre
    have hZV : (G z,z)∈V := hSU ⟨hS' hz,hzK⟩
    obtain ⟨c,P,hx,hl,hm,h0,hLoc⟩ := hPre
    obtain ⟨hFar,_,D',hdx,hdl,_⟩ := (hLoc t ⟨ht.le,le_rfl⟩).2.2.self_of_nhds
    obtain ⟨hMz,_,hMk,_⟩ := hPos z hzK
    have hpt : Q.selectedEnd.ι (c t)=Q.selectedEnd.ι (G z) := by
      rw [←hdx,←hMk,←hm,←hdl,D'.c.marked]
    have hGx : c t=G z := congrArg Subtype.val (Q.selectedEnd.embedded.injective
      (a₁:=⟨c t,(hR.trans hRA).trans_lt hFar⟩)
      (a₂:=⟨G z,(hR.trans_lt hRX).trans_le hMz⟩) hpt)
    have hZV' : (c t,P t)∈V := by rw [hGx,hm]; exact hZV
    obtain ⟨k,hLong⟩ := hNew t ht c P hZV' h0 hLoc
    exact ⟨t+δ,le_rfl,k,hx ▸ hl ▸ hLong⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_compact_true_marked_annuli_integrate_local_native_restarts
