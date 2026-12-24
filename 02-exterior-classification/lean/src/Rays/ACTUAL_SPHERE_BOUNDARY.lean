import DOC_ACTUAL_RELATIVE_CAUSAL_CLOSED_GRAPH_R2
import DOC_ACTUAL_PROJECTED_CONNECTOR_DIAMOND
import DOC_ACTUAL_FAR_SPHERE_LIFTS_R2
import DOC_ACTUAL_PROPER_FREE_ACTION_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

theorem saturation_inside : H.saturatedEnd ⊆ H.outside := by
  rintro _ ⟨t,y,⟨u,hu,rfl⟩,rfl⟩
  have h := (H.actualTailCut ⟨u,hu⟩).val.property
  rw [H.actualTailCut_val] at h
  exact H.outside_stationary t h

def upperPast (K : Set H.outside) : Set M :=
  chronoPast H.g H.timeDirection (Subtype.val '' K)

theorem upperPast_open (K : Set H.outside) : IsOpen (H.upperPast K) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,h⟩
  have ho := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction q
  exact Filter.mem_of_superset (ho.mem_nhds h) (fun _ hx => ⟨q,hq,hx⟩)

/-- A common lower event and compact relative diamond keep the limit
in the actual DOC, even when the limit was taken in all of spacetime. -/
theorem upperPast_attain {K : Set H.outside} (hK : IsCompact K) {p : M}
    (hp : p ∈ closure (H.upperPast K)) (hf : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ x : H.outside, x.val = p ∧ ∃ y ∈ K, CausalIn H.g H.timeDirection H.outside x y := by
  let _ : T2Space M := H.hausdorff
  obtain ⟨b,hb,hl⟩ := hf
  let l : H.outside := ⟨b,H.saturation_inside hb⟩
  let I := {q : M | Chronological H.g H.timeDirection b q}
  have hI : IsOpen I := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction b
  obtain ⟨u,hu⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  obtain ⟨D,hD,hd⟩ := H.actualProjectedConnectors_compactDiamond u hu (insert l K) (hK.insert _)
  let J := {z : H.outside × H.outside | CausalIn H.g H.timeDirection H.outside z.1 z.2}
  let A := (D ×ˢ K) ∩ J
  let f := fun z : H.outside × H.outside => z.1.val
  have hc : IsCompact A := (hD.prod hK).inter_right H.actualRelativeCausal_closedGraph
  have hcl : IsClosed (f '' A) := (hc.image (continuous_subtype_val.comp continuous_fst)).isClosed
  have hsub : I ∩ H.upperPast K ⊆ f '' A := by
    rintro q ⟨hq,y,⟨v,hv,rfl⟩,hy⟩
    have hq' : q ∈ H.outside :=
      ⟨by
          obtain ⟨a,ha,h⟩ := v.property.1
          exact ⟨a,ha,chronological_trans _ _ hy h⟩,
       ⟨b,hb,hq⟩⟩
    let z : H.outside := ⟨q,hq'⟩
    have h₁ : CausalIn H.g H.timeDirection H.outside l z :=
      chronological_to_relative_actual _ _ H.saturatedEnd hq l.property hq'
    have h₂ : CausalIn H.g H.timeDirection H.outside z v :=
      chronological_to_relative_actual _ _ H.saturatedEnd hy hq' v.property
    exact ⟨(z,v),⟨⟨hd l (mem_insert _ _) v (mem_insert_of_mem _ hv) z h₁ h₂,hv⟩,h₂⟩,rfl⟩
  have hm : p ∈ closure (I ∩ H.upperPast K) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp hp (V ∩ I)
      (inter_mem hV (hI.mem_nhds hl))
    exact ⟨q,hq.1,hq.2,hq'⟩
  obtain ⟨⟨x,y⟩,⟨⟨_,hy⟩,hxy⟩,he⟩ := closure_minimal hsub hcl hm
  exact ⟨x,he,y,hy,hxy⟩

variable {R : ℝ}
def sphereAt (hR : H.R < R) (t : ℝ) (a : ActualEndUnitSphere) : H.outside :=
  stationaryRestriction H.flow H.outside H.outside_stationary t (H.actualSphereChart hR a)

theorem sphereAt_cont (hR : H.R < R) (t : ℝ) : Continuous (H.sphereAt hR t) :=
  H.actualOrbitActionMap_continuous.snd.comp (continuous_const.prodMk (H.actualSphereChart_continuous hR))

theorem sphereAt_compact (hR : H.R < R) (t : ℝ) : IsCompact (range (H.sphereAt hR t)) := by
  let _ : CompactSpace ActualEndUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact isCompact_range (H.sphereAt_cont hR t)

def spherePast (hR : H.R < R) (t : ℝ) := H.upperPast (range (H.sphereAt hR t))

theorem spherePast_frontier {hR : H.R < R} {t : ℝ} {p : M}
    (hp : p ∈ frontier (H.spherePast hR t)) (hf : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    ∃ x : H.outside, x.val = p ∧
      (∃ a, CausalIn H.g H.timeDirection H.outside x (H.sphereAt hR t a)) ∧
      ∀ a, ¬ Chronological H.g H.timeDirection x.val (H.sphereAt hR t a).val := by
  obtain ⟨x,hx,_,⟨a,rfl⟩,hc⟩ := H.upperPast_attain (H.sphereAt_compact hR t) hp.1 hf
  refine ⟨x,hx,⟨a,hc⟩,?_⟩
  intro b hb
  have ho : IsOpen (H.spherePast hR t) := H.upperPast_open _
  apply hp.2
  rw [ho.interior_eq,← hx]
  exact ⟨_,⟨H.sphereAt hR t b,mem_range_self b,rfl⟩,hb⟩

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.saturation_inside
#print axioms EMClassification.ClassificationInput.upperPast_open
#print axioms EMClassification.ClassificationInput.upperPast_attain
#print axioms EMClassification.ClassificationInput.sphereAt_cont
#print axioms EMClassification.ClassificationInput.sphereAt_compact
#print axioms EMClassification.ClassificationInput.spherePast_frontier
