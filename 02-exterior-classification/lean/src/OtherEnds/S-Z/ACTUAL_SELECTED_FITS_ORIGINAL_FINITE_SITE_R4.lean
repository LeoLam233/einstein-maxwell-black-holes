import TOD6_OTHER_END_ACTUAL_SELECTED_ESCAPES_AMBIENT_COMPACT_R3
import TOD6_OTHER_END_ACTUAL_CONNECTED_MARKING_MATCHES_ONE_SITE
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The truly escaping selected marking eventually lies in one
member of the finite original cover. Consequently all other original
members miss that same selected remote sub-tail. This does not
assume an index for the distinguished marking in the input. -/
theorem ClassificationInput.other_end_actual_selected_tail_fits_one_original_finite_site
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ i : Fin H.endCount, ∃ R > H.R,
      endTail H.selectedEnd.ι R ⊆ endTail (H.finiteEnds i).ι (H.finiteEnds i).R₀ ∧
      ∀ j : Fin H.endCount, j ≠ i →
        Disjoint (endTail (H.finiteEnds j).ι (H.finiteEnds j).R₀)
          (endTail H.selectedEnd.ι R) := by
  obtain ⟨R,hR,hEsc⟩ :=
    H.other_end_actual_selected_escaping_labels_avoid_every_ambient_compact
      H.compact_part H.compact_part_compact
  let E := H.selectedEnd
  let D : Set SpaceModel := {x | R < ‖x‖}
  let A := E.cutChart '' D
  have hRF : E.R₀ < R := H.beyond_original_radius.trans hR
  have hP : IsPathConnected D := actualFarSpatialTail_pathConnected R (E.R₀_pos.trans hRF).le
  have hc : ContinuousOn E.cutChart D :=
    E.chartSmooth.continuousOn.mono (fun _ h => hRF.trans h)
  have hA : IsPreconnected A := hP.isConnected.isPreconnected.image E.cutChart hc
  have hN : A.Nonempty := hP.nonempty.image E.cutChart
  let U := fun i : Fin H.endCount => (H.finiteEnds i).site
  have hOpen : ∀ i, IsOpen (U i) := fun i => (H.finiteEnds i).site_open
  have hDis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    let a := H.finiteEnds i
    let b := H.finiteEnds j
    have hLeft : H.cut.inclusion p ∈ endTail a.ι a.R₀ :=
      ⟨a.cutChartInverse p,a.chartInv hpi,
        (a.sameCut (a.chartInv hpi)).trans (congrArg H.cut.inclusion (a.chartRight hpi))⟩
    have hRight : H.cut.inclusion p ∈ endTail b.ι b.R₀ :=
      ⟨b.cutChartInverse p,b.chartInv hpj,
        (b.sameCut (b.chartInv hpj)).trans (congrArg H.cut.inclusion (b.chartRight hpj))⟩
    exact Set.disjoint_left.mp (H.end_tails_disjoint hij) hLeft hRight
  have hCov : A ⊆ ⋃ i, U i := by
    rintro _ ⟨x,hx,rfl⟩
    have hEq := E.sameCut (hRF.trans hx)
    have hCl : E.ι x ∈ closure (range H.cut.inclusion) :=
      subset_closure ⟨E.cutChart x,hEq.symm⟩
    rw [H.cover_closure] at hCl
    obtain hK | hsite := hCl
    · exact (hEsc x hx hK).elim
    · obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hsite
      have hY := (H.finiteEnds i).sameCut hy
      have hyx : (H.finiteEnds i).cutChart y = E.cutChart x :=
        H.cut.embedding.injective (hY.symm.trans (he.trans hEq))
      exact mem_iUnion.mpr ⟨i,hyx ▸ (H.finiteEnds i).chartTo hy⟩
  obtain ⟨i,hi⟩ := other_end_connected_physical_tail_lies_in_one_disjoint_actual_site
    A hA hN U hOpen hDis hCov
  have hInc : endTail E.ι R ⊆ endTail (H.finiteEnds i).ι (H.finiteEnds i).R₀ := by
    rintro _ ⟨x,hx,rfl⟩
    let a := H.finiteEnds i
    have hx' : E.cutChart x ∈ a.site := hi ⟨x,hx,rfl⟩
    let y := a.cutChartInverse (E.cutChart x)
    have hy := a.chartInv hx'
    refine ⟨y,hy,?_⟩
    rw [a.sameCut hy,Function.comp_apply,a.chartRight hx']
    exact (E.sameCut (hRF.trans hx)).symm
  exact ⟨i,R,hR,hInc,fun j hj => (H.end_tails_disjoint hj).mono_right hInc⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_tail_fits_one_original_finite_site




