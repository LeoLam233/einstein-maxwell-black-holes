import Mathlib.Topology.Bases

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M]

/-- The germ of one genuine local exterior side. The set of sheets
is later supplied by the actual half-box / quadrant geometries.
A label remembers only its filter and base point, not a chart name. -/
structure OriginalExteriorSideGerm (sheets : M → Set (Set M)) where
  point : M
  germ : Filter M
  actual : ∃ V ∈ sheets point, point ∈ closure V ∧ germ = 𝓝[V] point

namespace OriginalExteriorSideGerm
variable {sheets : M → Set (Set M)}

def baseOpen (V : Set M) : Set (OriginalExteriorSideGerm sheets) :=
  {l | l.point ∈ V}

def germOpen (V : Set M) : Set (OriginalExteriorSideGerm sheets) :=
  {l | V ∈ l.germ}

def subbasis (sheets : M → Set (Set M)) : Set (Set (OriginalExteriorSideGerm sheets)) :=
  {W | (∃ V, IsOpen V ∧ W = baseOpen V) ∨ ∃ V, IsOpen V ∧ W = germOpen V}

instance topology : TopologicalSpace (OriginalExteriorSideGerm sheets) :=
  TopologicalSpace.generateFrom (subbasis sheets)

theorem isOpen_base (V : Set M) (hV : IsOpen V) :
    IsOpen (baseOpen V : Set (OriginalExteriorSideGerm sheets)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (show baseOpen V ∈ subbasis sheets from Or.inl ⟨V,hV,rfl⟩)

theorem isOpen_germ (V : Set M) (hV : IsOpen V) :
    IsOpen (germOpen V : Set (OriginalExteriorSideGerm sheets)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (show germOpen V ∈ subbasis sheets from Or.inr ⟨V,hV,rfl⟩)

theorem point_continuous : Continuous (@point M _ sheets) := by
  refine continuous_def.mpr ?_
  intro V hV
  exact isOpen_base V hV

theorem germ_neBot (p : OriginalExteriorSideGerm sheets) : NeBot p.germ := by
  obtain ⟨V,_,hp,hV⟩ := p.actual
  rw [hV]
  exact mem_closure_iff_nhdsWithin_neBot.mp hp

def sideSection (V U : Set M) (hV : ∀ p ∈ closure V∩U, V ∈ sheets p)
    (p : ↥(closure V∩U)) : OriginalExteriorSideGerm sheets :=
  ⟨p,𝓝[V] (p:M),⟨V,hV p p.property,p.property.1,rfl⟩⟩

theorem within_membership_open (C U : Set M) :
    IsOpen {p : M | U ∈ 𝓝[C] p} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  obtain ⟨V,hVp,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨W,hWV,hWo,hpW⟩ := mem_nhds_iff.mp hVp
  have hN : ∀ᶠ q in 𝓝 p, q ∈ W := hWo.mem_nhds hpW
  exact hN.mono (fun q hq =>
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨W,hWo.mem_nhds hq,fun r hr => hSub ⟨hWV hr.1,hr.2⟩⟩)

theorem section_continuous (V U : Set M) (hV : ∀ p ∈ closure V∩U, V ∈ sheets p) :
    Continuous (sideSection V U hV) := by
  change @Continuous (↥(closure V∩U)) (OriginalExteriorSideGerm sheets) _
    (TopologicalSpace.generateFrom (subbasis sheets)) (sideSection V U hV)
  rw [continuous_generateFrom_iff]
  intro W hw
  rcases hw with ⟨A,hA,rfl⟩|⟨A,_,rfl⟩
  · exact hA.preimage continuous_subtype_val
  · exact (within_membership_open V A).preimage continuous_subtype_val

end OriginalExteriorSideGerm
end
end EMClassification
#print axioms EMClassification.OriginalExteriorSideGerm.point_continuous
#print axioms EMClassification.OriginalExteriorSideGerm.germ_neBot
#print axioms EMClassification.OriginalExteriorSideGerm.section_continuous
