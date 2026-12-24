import Mathlib.Topology.Connected.Clopen

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Local tube inverses give uniqueness of a continuing lift on its
connected parameter domain, even if the tube overlaps itself in spacetime. -/
theorem horizon_generator_lift_unique_on_connected_domain
    {X Y M : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (Ψ : Y → M)
    (hLocal : ∀ y : Y, ∃ U ∈ 𝓝 y, InjOn Ψ U)
    (f g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (hProj : Ψ ∘ f = Ψ ∘ g) {a : X} (ha : f a = g a) :
    f = g := by
  let Q : Set X := {t | f t = g t}
  have hQ : IsClosed Q := isClosed_eq hf hg
  have hOpen : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨U,hU,hI⟩ := hLocal (f t)
    have hT : f t = g t := ht
    have hUg : U ∈ 𝓝 (g t) := by rwa [← hT]
    filter_upwards [hf.continuousAt.tendsto.eventually hU,hg.continuousAt.tendsto.eventually hUg]
      with s hs ht'
    exact hI hs ht' (congrFun hProj s)
  have he : Q = univ := (show IsClopen Q from ⟨hQ,hOpen⟩).eq_univ ⟨a,ha⟩
  funext t
  have h : t ∈ Q := by rw [he]; trivial
  exact h

end EMClassification
#print axioms EMClassification.horizon_generator_lift_unique_on_connected_domain