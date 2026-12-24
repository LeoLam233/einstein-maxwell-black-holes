import TOD4_S1_ACTUAL_ORIGINAL_CUT_AUXILIARY_TIMELIKE_BOX_R2
import Mathlib.Topology.Homeomorph.Lemmas

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Local range equality with the original cut in a fixed written ambient
chart. Since the physical inclusion is an embedding, a separate
branch cannot have a limit at this ordinary genuine cut point. -/
theorem actualS1_same_ambient_room_reads_entire_embedded_cut_germ
    {X Y M Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [TopologicalSpace Z]
    (i : X→M) (I : IsEmbedding i) (x : X) (k : X→Y)
    (d : M→Z) (b : Z→M) (dc : ContinuousAt d (i x))
    (DB : ∀ᶠ z in 𝓝 (i x), b (d z)=z)
    (E : OpenPartialHomeomorph (ℝ×Y) Z)
    (XE : (0,k x)∈E.source) (EX : E (0,k x)=d (i x))
    (inside : ∀ᶠ z in 𝓝 x,(0,k z)∈E.source ∧ E (0,k z)=d (i z))
    (axis : ∀ᶠ y in 𝓝 (k x), b (E (0,y))∈range i) :
    ∀ᶠ z in 𝓝 (i x),d z∈E.target ∧ (z∈range i ↔ (E.symm (d z)).1=0) := by
  have target : d (i x)∈E.target := EX ▸ E.map_source XE
  have back : E.symm (d (i x))=(0,k x) := EX ▸ E.left_inv XE
  have C : ContinuousAt E.symm (d (i x)) :=
    E.continuousOn_symm.continuousAt (E.open_target.mem_nhds target)
  have CZ : ContinuousAt (fun z=> (E.symm (d z)).2) (i x) :=
    continuous_snd.continuousAt.comp (C.comp dc)
  have A : ∀ᶠ z in 𝓝 (i x), b (E (0,(E.symm (d z)).2))∈range i :=
    CZ.tendsto.eventually (show ∀ᶠ y in 𝓝 ((E.symm (d (i x))).2),b (E (0,y))∈range i
      from by rw [back]; exact axis)
  obtain ⟨U,Uread,Uo,xU⟩ := mem_nhds_iff.mp inside
  obtain ⟨V,Vo,Ve⟩ := I.isInducing.isOpen_iff.mp Uo
  have xV : i x∈V := by change x∈i ⁻¹' V; rwa [Ve]
  filter_upwards [dc.tendsto.eventually (E.open_target.eventually_mem target),
      Vo.eventually_mem xV,A,DB] with z Z Vz Az DBz
  refine ⟨Z,?_⟩
  constructor
  · rintro ⟨u,rfl⟩
    have uU : u∈U := by rw [←Ve]; exact Vz
    obtain ⟨uS,Eu⟩ := Uread uU
    have h : E.symm (d (i u))=(0,k u) := Eu ▸ E.left_inv uS
    rw [h]
  · intro Z0
    have S : ((0,(E.symm (d z)).2):ℝ×Y) = E.symm (d z) := Prod.ext Z0.symm rfl
    rw [S,E.right_inv Z,DBz] at Az
    exact Az

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_ambient_room_reads_entire_embedded_cut_germ