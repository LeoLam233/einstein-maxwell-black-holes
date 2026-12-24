import C30RTod5ActualProductRimsR4
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

namespace EMClassification.Tod4
open Set Function Topology Filter
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The actual inner angular bodies and the actual outer sphere may
come with different real chart models. Keep their own smooth atlases
and only write the angular *coordinates* into one shared vector space.
The resulting genuine orbit chart transitions are smooth before any
signed cut gap is introduced. -/
theorem c30rTod5_the_actual_written_log_products_have_all_their_old_core_and_end_transitions_in_one_native_filling_model
    {Q E I : Type*}[TopologicalSpace Q][NormedAddCommGroup E][NormedSpace ℝ E]
    {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z]
    [ChartedSpace Z Q]
    {Y X:I→Type*}[∀ i,TopologicalSpace (Y i)]
    [∀ i,NormedAddCommGroup (X i)][∀ i,NormedSpace ℝ (X i)]
    [∀ i,ChartedSpace (X i) (Y i)]{J:I→Type*}
    (e : ∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (θ : ∀i,J i→OpenPartialHomeomorph (Y i) E)
    (core : Q→OpenPartialHomeomorph Q (ℝ×E))
    (p : I→OpenPartialHomeomorph ℝ ℝ)
    (pf : ∀i,ContDiffOn ℝ ∞ (p i) (p i).source)
    (pb : ∀i,ContDiffOn ℝ ∞ (p i).symm (p i).target)
    (forward : ∀i,ContMDiffOn 𝓘(ℝ,Z) (RModel.prod 𝓘(ℝ,X i)) ∞ (e i) (e i).source)
    (backward : ∀i,ContMDiffOn (RModel.prod 𝓘(ℝ,X i)) 𝓘(ℝ,Z) ∞ (e i).symm (e i).target)
    (angularForward : ∀i j,ContMDiffOn 𝓘(ℝ,X i) 𝓘(ℝ,E) ∞ (θ i j) (θ i j).source)
    (angularBackward : ∀i j,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,X i) ∞ (θ i j).symm (θ i j).target)
    (coreForward : ∀p,ContMDiffOn 𝓘(ℝ,Z) 𝓘(ℝ,ℝ×E) ∞ (core p) (core p).source)
    (coreBackward : ∀p,ContMDiffOn 𝓘(ℝ,ℝ×E) 𝓘(ℝ,Z) ∞ (core p).symm (core p).target) :
    let g : (Q⊕(Σ i,J i))→OpenPartialHomeomorph Q (ℝ×E) :=
      fun j=>j.elim core (c30rTod5PhysicalRimChart e p θ)
    ∀ j k,ContDiffOn ℝ ∞ ((g k)∘(g j).symm)
      {z | z∈(g j).target ∧ (g j).symm z∈(g k).source}:=by
  classical
  intro g
  let P:=𝓘(ℝ,ℝ×E)
  let R:=𝓘(ℝ,Z)
  have fs(j:Q⊕(Σ i,J i)):ContMDiffOn R P ∞ (g j) (g j).source:=by
    cases j with
    | inl q => exact coreForward q
    | inr j =>
      let J₀:=RModel.prod 𝓘(ℝ,X j.1)
      let a:=((p j.1).prod (θ j.1 j.2))
      have af:ContMDiffOn J₀ P ∞ a a.source:=by
        change ContMDiffOn J₀ P ∞ (fun z:ℝ×Y j.1=>(p j.1 z.1,θ j.1 j.2 z.2))
          ((p j.1).source×ˢ(θ j.1 j.2).source)
        exact ((pf j.1).contMDiffOn.comp contMDiff_fst.contMDiffOn (fun _ h=>h.1)).prodMk_space
          ((angularForward j.1 j.2).comp contMDiff_snd.contMDiffOn (fun _ h=>h.2))
      exact af.comp ((forward j.1).mono (fun _ h=>h.1)) (fun _ h=>h.2)
  have bs(j:Q⊕(Σ i,J i)):ContMDiffOn P R ∞ (g j).symm (g j).target:=by
    cases j with
    | inl q => exact coreBackward q
    | inr j =>
      let J₀:=RModel.prod 𝓘(ℝ,X j.1)
      let a:=((p j.1).prod (θ j.1 j.2))
      have af:ContMDiffOn P J₀ ∞ a.symm a.target:=by
        change ContMDiffOn P J₀ ∞ (fun z:ℝ×E=>((p j.1).symm z.1,(θ j.1 j.2).symm z.2))
          ((p j.1).target×ˢ(θ j.1 j.2).target)
        exact ((pb j.1).contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn (fun _ h=>h.1)).prodMk
          ((angularBackward j.1 j.2).comp contDiff_snd.contMDiff.contMDiffOn (fun _ h=>h.2))
      exact (backward j.1).comp (af.mono (fun _ h=>h.1)) (fun _ h=>h.2)
  intro j k
  exact contMDiffOn_iff_contDiffOn.mp ((fs k).comp ((bs j).mono (fun _ h=>h.1)) (fun _ h=>h.2))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_written_log_products_have_all_their_old_core_and_end_transitions_in_one_native_filling_model
