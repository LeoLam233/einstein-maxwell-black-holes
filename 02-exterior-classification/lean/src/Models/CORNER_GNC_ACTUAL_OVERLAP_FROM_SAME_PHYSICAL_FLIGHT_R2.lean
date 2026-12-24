
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3
import Mathlib.Topology.Connected.Clopen

/-! Two different local immersions into the original D∞ transport the
same rescaled cut and transverse initial vector to the same physical
endpoint. Triple consistency uses local, not global, injectivity of the
receiving immersion, and therefore preserves separate labels. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem gnc_true_transverse_overlap_has_same_original_endpoint
    (H:ClassificationInput (M:=M) (S:=S))
    (u₁ u₂ v₁ v₂ : M×SpaceTimeModel)
    (hbase:u₁.1=u₂.1) (hvel:u₁.2=u₂.2)
    (C₁:H.Flight 1 u₁ v₁) (C₂:H.Flight 1 u₂ v₂) :
    v₁.1=v₂.1 := by
  have U : u₁=u₂ := Prod.ext hbase hvel
  exact congrArg Prod.fst ((H.actualExpPhase_eq_of_true_flight C₁).symm.trans
    (U.symm ▸ H.actualExpPhase_eq_of_true_flight C₂))

omit [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] in
theorem gnc_actual_triple_overlap_same_map_on_connected_physical_interior
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (O:Set X) (conn:IsPreconnected O) (f g:X→Y) (projection:Y→M)
    (hf:ContinuousOn f O) (hg:ContinuousOn g O)
    (loc:∀x∈O,∃ V∈𝓝 (f x),InjOn projection V)
    (same:∀ x∈O,projection (f x)=projection (g x))
    (seed:∃ x∈O,f x=g x) :
    EqOn f g O := by
  let _ : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp conn
  let F:=fun x:O=>f x.val
  let G:=fun x:O=>g x.val
  have FC : Continuous F := continuousOn_iff_continuous_domRestrict.mp hf
  have GC : Continuous G := continuousOn_iff_continuous_domRestrict.mp hg
  let A : Set O := {x|F x=G x}
  have AC : IsClosed A := isClosed_eq FC GC
  have AO : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have eq : F x=G x := hx
    obtain ⟨V,Vx,VI⟩:=loc x.val x.property
    have Fm : ∀ᶠ y in 𝓝 x,F y∈V := FC.continuousAt.eventually Vx
    have Gy : V∈𝓝 (G x) := eq ▸ Vx
    have Gm : ∀ᶠ y in 𝓝 x,G y∈V := GC.continuousAt.eventually Gy
    filter_upwards [Fm,Gm] with y fy gy
    exact VI fy gy (same y.val y.property)
  obtain ⟨x,xO,X⟩:=seed
  have AN : A.Nonempty := ⟨⟨x,xO⟩,X⟩
  have all : A=univ := IsClopen.eq_univ ⟨AC,AO⟩ AN
  intro y hy
  exact (all.symm ▸ (mem_univ (⟨y,hy⟩:O)) : (⟨y,hy⟩:O)∈A)

theorem gnc_actual_triple_overlap_extends_to_closed_true_quadrant
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (O:Set X) (f g:X→Y) (hf:ContinuousOn f (closure O)) (hg:ContinuousOn g (closure O))
    (h:EqOn f g O) :
    EqOn f g (closure O) := by
  intro x hx
  have : NeBot (𝓝[O] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have F : Tendsto f (𝓝[O] x) (𝓝 (f x)) := (hf x hx).mono subset_closure
  have G : Tendsto g (𝓝[O] x) (𝓝 (g x)) := (hg x hx).mono subset_closure
  have EQ : f=ᶠ[𝓝[O] x]g := by
    have hn : ∀ᶠ y in 𝓝[O] x,y∈O := self_mem_nhdsWithin
    exact hn.mono h
  exact tendsto_nhds_unique F (G.congr' EQ.symm)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_true_transverse_overlap_has_same_original_endpoint
#print axioms EMClassification.WedgeEdge.gnc_actual_triple_overlap_same_map_on_connected_physical_interior
#print axioms EMClassification.WedgeEdge.gnc_actual_triple_overlap_extends_to_closed_true_quadrant
