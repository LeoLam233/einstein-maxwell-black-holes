import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import Mathlib.Topology.Separation.Regular

open Set Filter
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Shrink genuine covering sites to finitely many causally convex stations
and open cores whose closures stay inside their stations. Compactness is
used on the base diamond, never on its full covering preimage. -/
theorem ClassificationInput.actualCausalStationCores
    (H : ClassificationInput (M:=M) (S:=S))
    (K : Set H.outside) (hK : IsCompact K)
    (site : K → Set H.outside) (hsite : ∀ x, IsOpen (site x))
    (hcenter : ∀ x : K, x.val ∈ site x) :
    ∃ (t : Finset K) (N V : K → Set H.outside),
      (K ⊆ ⋃ x ∈ t, V x) ∧
      ∀ x, IsOpen (N x) ∧ x.val ∈ N x ∧ N x ⊆ site x ∧
        IsCausallyConvexIn H.g H.timeDirection H.outside (N x) ∧
        IsOpen (V x) ∧ x.val ∈ V x ∧ closure (V x) ⊆ N x := by
  classical
  let _ : T2Space M := H.hausdorff
  let _ : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (H := SpaceTimeModel) (M := M)
  let _ : LocallyCompactSpace H.outside := H.actualOutside_isOpen.locallyCompactSpace
  have hs (x : K) :
      ∃ N : Set H.outside, IsOpen N ∧ x.val ∈ N ∧ N ⊆ site x ∧
        IsCausallyConvexIn H.g H.timeDirection H.outside N :=
    H.globally_hyperbolic.1 x.val (site x) (hsite x) (hcenter x)
  choose N hNopen hNx hNsite hNconv using hs
  have hc (x : K) :
      ∃ V : Set H.outside, IsOpen V ∧ x.val ∈ V ∧ closure V ⊆ N x := by
    obtain ⟨V,⟨hx,ho⟩,hcl⟩ :=
      (hasBasis_opens_closure x.val).mem_iff.mp ((hNopen x).mem_nhds (hNx x))
    exact ⟨V,ho,hx,hcl⟩
  choose V hVo hVx hVcl using hc
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V hVo (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,hVx ⟨x,hx⟩⟩)
  exact ⟨t,N,V,ht,fun x => ⟨hNopen x,hNx x,hNsite x,hNconv x,hVo x,hVx x,hVcl x⟩⟩

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCausalStationCores
