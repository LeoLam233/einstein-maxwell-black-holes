import DOC_PATHCLASS_PREFIX_CONTINUOUS_R3
import Mathlib.Topology.Connected.PathConnected

open Set Function
namespace EMClassification

private theorem actualClass_eq_of_cast {X : Type*} [TopologicalSpace X] {a x y : X}
    (p : Path a x) (q : Path a y) (e : x = y) (h : p = q.cast rfl e) :
    (⟨x,Path.Homotopic.Quotient.mk p⟩ : actualPathClassCover a) =
      ⟨y,Path.Homotopic.Quotient.mk q⟩ := by
  cases e
  rw [Path.cast_rfl_rfl] at h
  rw [h]

/-- Every point in the actual path-class space is reached by the
continuous lift of a representing path starting at the constant class. -/
theorem actualPathClass_pathConnected {X : Type*} [TopologicalSpace X]
    [ChartedSpace SpaceTimeModel X] (x0 : X) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    PathConnectedSpace (actualPathClassCover x0) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let u : actualPathClassCover x0 := ⟨x0,Path.Homotopic.Quotient.mk (Path.refl x0)⟩
  have hall (y : actualPathClassCover x0) : Joined u y := by
    obtain ⟨x,c⟩ := y
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    let f : unitInterval → actualPathClassCover x0 := fun t =>
      ⟨p t,Path.Homotopic.Quotient.mk (actualPathPrefix p t)⟩
    have hf : Continuous f := by
      have h := actualPathClassPrefix_continuous x0 x0 x (Path.Homotopic.Quotient.refl x0) p
      simp only [Path.Homotopic.Quotient.refl_trans] at h
      exact h
    refine ⟨⟨⟨f,hf⟩,?_,?_⟩⟩
    · apply actualClass_eq_of_cast (actualPathPrefix p 0) (Path.refl x0) p.source
      apply Path.ext
      funext t
      change p (actualUnitIntervalAffineLeg 0 0 t) = x0
      have hh : actualUnitIntervalAffineLeg 0 0 t = 0 := by
        apply Subtype.ext
        change (1-(t:ℝ))*((0:unitInterval):ℝ)+(t:ℝ)*((0:unitInterval):ℝ) = _
        simp
      rw [hh,p.source]
    · apply actualClass_eq_of_cast (actualPathPrefix p 1) p p.target
      apply Path.ext
      funext t
      change p (actualUnitIntervalAffineLeg 0 1 t) = p t
      have hh : actualUnitIntervalAffineLeg 0 1 t = t := by
        apply Subtype.ext
        change (1-(t:ℝ))*((0:unitInterval):ℝ)+(t:ℝ)*((1:unitInterval):ℝ) = _
        simp
      rw [hh]
  exact ⟨⟨u⟩,fun x y => (hall x).symm.trans (hall y)⟩

/-- If distinct stationary lines never communicate, their open
timelike futures separate the space. The argument only uses one
reference worldline per sheet and does not presume that the entire
stationary end already splits. -/
theorem actualCover_line_communication {Y I : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] (C : Y → Y → Prop)
    (ho : IsOpen {w : Y × Y | C w.1 w.2})
    (ht : ∀ ⦃x y z⦄, C x y → C y z → C x z)
    (γ : I → ℝ → Y)
    (hc : ∀ y, (∃ i t, C (γ i t) y) ∧ (∃ j s, C y (γ j s)))
    (hn : ∀ i j t s, C (γ i t) (γ j s) → i=j) :
    Subsingleton I := by
  let U := fun i => {y | ∃ t, C (γ i t) y}
  have hU (i : I) : IsOpen (U i) := by
    have he : U i = ⋃ t, {y | C (γ i t) y} := by ext; simp [U]
    rw [he]
    exact isOpen_iUnion (fun t => ho.preimage (continuous_const.prodMk continuous_id))
  have hm (i : I) : γ i 0 ∈ U i := by
    obtain ⟨k,t,hk⟩ := (hc (γ i 0)).1
    exact ⟨t,hn k i t 0 hk ▸ hk⟩
  have huniq {i j : I} {y : Y} (h : y ∈ U i) (g : y ∈ U j) : i=j := by
    obtain ⟨k,s,hk⟩ := (hc y).2
    obtain ⟨t,hi⟩ := h
    obtain ⟨r,hj⟩ := g
    exact (hn i k t s (ht hi hk)).trans (hn j k r s (ht hj hk)).symm
  constructor
  intro i j
  by_contra hne
  let V := ⋃ k : {k : I // i ≠ k}, U k.val
  have hV : IsOpen V := isOpen_iUnion (fun k => hU k.val)
  have hcover : (univ : Set Y) ⊆ U i ∪ V := by
    intro y _
    obtain ⟨k,t,h⟩ := (hc y).1
    by_cases e : i=k
    · exact Or.inl ⟨t,e.symm ▸ h⟩
    exact Or.inr (mem_iUnion.mpr ⟨⟨k,e⟩,t,h⟩)
  have hj : γ j 0 ∈ V := mem_iUnion.mpr ⟨⟨j,hne⟩,hm j⟩
  obtain ⟨y,_,hi,hy⟩ := isPreconnected_univ (U i) V (hU i) hV hcover
    ⟨_,mem_univ _,hm i⟩ ⟨_,mem_univ _,hj⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  exact k.property (huniq hi hk)

end EMClassification
#print axioms EMClassification.actualPathClass_pathConnected
#print axioms EMClassification.actualCover_line_communication
