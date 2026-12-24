import C30RSeatEndsThePhysicalStationaryTranslationOfOneActualNormalFibreIsUnaffectedByChangingItsOriginalSourceAndReceivingLocalReadersR2
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Ω" => (ℝ×ℝ)

/-- Gluing keeps the actual germ of each price. All-order regularity can
therefore be read in that region's genuine material angle coordinates without
assuming a priori that an arbitrary measurable selector is smooth. -/
theorem matching_positive_multipliers_on_a_finite_open_invariant_material_cover_give_one_locally_identical_stationary_clock_on_the_whole_positive_physical_normal_tube
    {M C:Type*}[TopologicalSpace C](motion:ℝ→M→M)(P:ℝ→C→C)(f:Ω×C→M)
    (U:Fin 3→Set C)(op:∀i,IsOpen (U i))(all:∀y,∃i,y∈U i)(inv:∀i s y,P s y∈U i↔y∈U i)
    (k:Fin 3→ℝ→C→ℝ)(T a:ℝ)
    (data:∀i y,y∈U i→(∀s,0<k i s y) ∧ k i 0 y=1 ∧ k i T y=a ∧
      (∀s t,k i (s+t) y=k i t y*k i s (P t y)) ∧ ∀s,sameStationaryNormalFibre motion P f s y (k i s y))
    (matchOn:∀i j s y,y∈U i→y∈U j→k i s y=k j s y):
    ∃g:ℝ→C→ℝ,(∀s y,0<g s y) ∧ (∀y,g 0 y=1) ∧ (∀y,g T y=a) ∧
      (∀s t y,g (s+t) y=g t y*g s (P t y)) ∧
      (∀s y,sameStationaryNormalFibre motion P f s y (g s y)) ∧
      (∀i s y,y∈U i→g s y=k i s y) ∧
      ∀i s y,y∈U i→(fun z:ℝ×C=>g z.1 z.2)=ᶠ[𝓝 (s,y)](fun z=>k i z.1 z.2):=by
  classical
  choose sel has using all
  let g:=fun s y=>k (sel y) s y
  have eq(i:Fin 3)(s:ℝ)(y:C)(h:y∈U i): g s y=k i s y:=matchOn _ i s y (has y) h
  have atY(y:C):=data (sel y) y (has y)
  refine ⟨g,fun s y=>(atY y).1 s,fun y=>(atY y).2.1,fun y=>(atY y).2.2.1,?_,fun s y=>(atY y).2.2.2.2 s,eq,?_⟩
  · intro s t y
    have mem:P t y∈U (sel y):=(inv _ t y).2 (has y)
    rw [eq (sel y) s (P t y) mem]
    exact (atY y).2.2.2.1 s t
  · intro i s y yi
    have localU:∀ᶠ z:ℝ×C in 𝓝 (s,y),z.2∈U i:=continuous_snd.continuousAt.eventually ((op i).mem_nhds yi)
    exact localU.mono (fun z h=>eq i z.1 z.2 h)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.matching_positive_multipliers_on_a_finite_open_invariant_material_cover_give_one_locally_identical_stationary_clock_on_the_whole_positive_physical_normal_tube
