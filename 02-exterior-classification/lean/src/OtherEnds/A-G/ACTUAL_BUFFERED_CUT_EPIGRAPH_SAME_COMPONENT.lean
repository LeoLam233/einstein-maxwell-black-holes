import TOD2_WEDGE_TRUE_EPIGRAPH_PATH_R2
import Mathlib.Topology.Connected.Basic
open Set Function
namespace EMClassification

/-- The whole buffered physical epigraph stays in the original cut
component once one of its strict interior points does. The common
height is strictly below the top of this very room. -/
theorem other_end_actual_buffered_cut_epigraph_in_same_component
    {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M]
    (U : Set Y) (hU : IsPreconnected U) (a : Y → ℝ) (H c : ℝ)
    (hc : c < H) (hBot : ∀ y ∈ U, a y < c)
    (F : Y × ℝ → M) (hF : ContinuousOn F (originalWedgeEpigraph a U H))
    (D : Set M) (hMap : MapsTo F (originalWedgeEpigraph a U H) D)
    (x₀ : M) (q₀ : Y × ℝ) (hq₀ : q₀ ∈ originalWedgeEpigraph a U H)
    (hBase : F q₀ ∈ connectedComponentIn D x₀) :
    MapsTo F (originalWedgeEpigraph a U H) (connectedComponentIn D x₀) := by
  let C := connectedComponentIn D x₀
  have hVertical (y : Y) (hy : y ∈ U) :
      IsPreconnected ((fun t => F (y,t)) '' Ioo (a y) H) ∧
        (fun t => F (y,t)) '' Ioo (a y) H ⊆ D := by
    have hE : MapsTo (fun t : ℝ => (y,t)) (Ioo (a y) H) (originalWedgeEpigraph a U H) :=
      fun _ ht => ⟨hy,ht.1,ht.2⟩
    refine ⟨isPreconnected_Ioo.image _ (hF.comp (continuous_const.prodMk continuous_id).continuousOn hE),?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hMap (hE ht)
  have hAtTop (y : Y) (hy : y ∈ U) : F (y,c) ∈ D := hMap ⟨hy,hBot y hy,hc⟩
  have hTopPre : IsPreconnected ((fun y => F (y,c)) '' U) := by
    exact hU.image _ (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy,hBot _ hy,hc⟩))
  have hTopSub : (fun y => F (y,c)) '' U ⊆ D := by
    rintro _ ⟨y,hy,rfl⟩
    exact hAtTop y hy
  have hFrom := hVertical q₀.1 hq₀.1
  have hSeed : F (q₀.1,c) ∈ C := by
    have he : connectedComponentIn D (F q₀) = C := (connectedComponentIn_eq hBase).symm
    rw [←he]
    exact hFrom.1.subset_connectedComponentIn ⟨q₀.2,⟨hq₀.2.1,hq₀.2.2⟩,rfl⟩ hFrom.2
      ⟨c,⟨hBot q₀.1 hq₀.1,hc⟩,rfl⟩
  have hTop : (fun y => F (y,c)) '' U ⊆ C := by
    have he : connectedComponentIn D (F (q₀.1,c)) = C := (connectedComponentIn_eq hSeed).symm
    rw [←he]
    exact hTopPre.subset_connectedComponentIn ⟨q₀.1,hq₀.1,rfl⟩ hTopSub
  intro q hq
  have hV := hVertical q.1 hq.1
  have hTopQ : F (q.1,c) ∈ C := hTop ⟨q.1,hq.1,rfl⟩
  have he : connectedComponentIn D (F (q.1,c)) = C := (connectedComponentIn_eq hTopQ).symm
  change F q ∈ C
  rw [←he]
  exact hV.1.subset_connectedComponentIn ⟨c,⟨hBot q.1 hq.1,hc⟩,rfl⟩ hV.2
    ⟨q.2,⟨hq.2.1,hq.2.2⟩,rfl⟩

end EMClassification
#print axioms EMClassification.other_end_actual_buffered_cut_epigraph_in_same_component