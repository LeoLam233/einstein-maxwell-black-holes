import C30RTod5TheActualLateOuterCutContainsTheEntireOriginalHarmonicCartesianAnnulusOnBothUnchangedSignedPages

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {K Q:Type*}[TopologicalSpace K][TopologicalSpace Q]{d:K→ℝ}

/-- The two physical Cartesian annuli write the same value of the
already solved even height. This gives an open germ at every point
on the actual whole annulus, rather than a second choice of height. -/
theorem c30rTod5_the_two_actual_harmonic_page_receivers_read_the_same_original_even_height_on_their_whole_open_annulus
    (q:K→Q)(k:OpenPartialHomeomorph Q SpaceModel)
    (e:Bool→OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (A:Set SpaceModel)(U:Set Q)
    (src:∀b x,x∈(e b).source↔q x.val.2∈U ∧ actualFillingDoubleOpenSide d b x)
    (tgt:∀b,(e b).target=A)
    (read:∀b x,e b x=k (q x.val.2))
    (incl:∀b j,q j∈U→actualFillingDoubleIncl d b j∈(e b).source ∧
      e b (actualFillingDoubleIncl d b j)=k (q j))
    (u:ActualFillingDouble d→ℝ)
    (even:∀j:K,u (actualFillingDoubleIncl d false j)=u (actualFillingDoubleIncl d true j)):
    let w:=u∘(e true).symm
    (∀b y,y∈A→(u∘(e b).symm)=ᶠ[𝓝 y] w) ∧
    (∀b x,x∈(e b).source→w (e b x)=u x) ∧
    Disjoint (e true).source (e false).source:=by
  intro w
  have O:IsOpen A:=tgt true ▸ (e true).open_target
  have eq(b:Bool)(y:SpaceModel)(hy:y∈A):(u∘(e b).symm) y=w y:=by
    let x:=(e true).symm y
    have tx:y∈(e true).target:=(tgt true).symm ▸ hy
    have sx:x∈(e true).source:=(e true).map_target tx
    have uq:q x.val.2∈U:=((src true x).mp sx).1
    have eY:k (q x.val.2)=y:=(read true x).symm.trans ((e true).right_inv tx)
    have Y(c:Bool):(e c).symm y=actualFillingDoubleIncl d c x.val.2:=by
      obtain ⟨m,readM⟩:=incl c x.val.2 uq
      rw [eY] at readM
      rw [←readM,(e c).left_inv m]
    cases b with
    | true=>rfl
    | false=>
      change u ((e false).symm y)=u ((e true).symm y)
      rw [Y false,Y true]
      exact even x.val.2
  refine ⟨fun b y hy=>(O.eventually_mem hy).mono (eq b),?_,?_⟩
  · intro b x sx
    have t:e b x∈A:=tgt b ▸ (e b).map_source sx
    have h:=eq b (e b x) t
    rw [Function.comp_apply,(e b).left_inv sx] at h
    exact h.symm
  · apply Set.disjoint_left.mpr
    intro x a b
    have pa:=((src true x).mp a).2
    have pb:=((src false x).mp b).2
    change 0<x.val.1 at pa
    change x.val.1<0 at pb
    exact lt_asymm pa pb

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_harmonic_page_receivers_read_the_same_original_even_height_on_their_whole_open_annulus
