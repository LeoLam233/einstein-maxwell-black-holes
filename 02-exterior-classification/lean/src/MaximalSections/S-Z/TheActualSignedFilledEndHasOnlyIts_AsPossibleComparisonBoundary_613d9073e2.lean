import C30RTod5EveryLateInstalledCofinalCutCarriesItsExactOldGraphSolverWithNoIndependentCutOrAngularPhaseR8

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {Q I:Type*}[TopologicalSpace Q]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- On the actual signed double, a comparison end slab is compact,
all joined points of that end are interior, and every possible
boundary point is a true reference sphere of the same original log
writer on one of the two already existing pages. -/
theorem c30rTod5_the_true_signed_comparison_slab_ends_only_on_its_own_original_reference_depth_never_on_its_join
    (B:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (read:∀i,(B.room i:Set Q)=(e i).source)
    (dep:∀i,B.depth i=fun q=>(e i q).1)
    (finite:Pairwise (Disjoint on (fun i=>(e i).source)))
    (c:I→ℝ)(φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)
    (i:I)(h:ℝ)(late:B.start i≤h)(strict:h<c i):
    let K:=c30rTod5SameOriginalCut e c
    let d:K→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    let q (x:D):Q:=x.val.2.val
    let C:Set D:={x|q x∈(e i).source ∧ h≤(e i (q x)).1}
    IsCompact C ∧
    (∀x:D,x∈C→h<(e i (q x)).1→x∈interior C) ∧
    (∀x:D,x∈C→d x.val.2=0→x∈interior C) ∧
    ∀x∈C,x∈frontier C→
      (e i (q x)).1=h ∧ 0<d x.val.2 ∧
      ∃ y:Y i,(h,y)∈(e i).target ∧ q x=(e i).symm (h,y):=by
  classical
  intro K d D q C
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp X.compactCut
  have dc:Continuous d:=X.continuousRadius.comp continuous_subtype_val
  letI:CompactSpace D:=actualFillingDouble_compact d dc
  have qc:Continuous q:=continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have cc:IsClosed C:=by
    have eq:C=q ⁻¹' ((B.room i:Set Q)∩(B.depth i) ⁻¹' Ici h):=by
      rw [read i,dep i]
      rfl
    rw [eq]
    exact (B.closedHigh i h late).preimage qc
  have inside(x:D)(hx:x∈C)(high:h<(e i (q x)).1):x∈interior C:=by
    let V:Set D:=q ⁻¹' (B.above i h:Set Q)
    have vo:IsOpen V:=(B.above i h).isOpen.preimage qc
    have s:V⊆C:=by
      intro y hy
      change q y∈(B.room i:Set Q) ∧ h<B.depth i (q y) at hy
      rw [read i,dep i] at hy
      exact ⟨hy.1,hy.2.le⟩
    have xV:x∈V:=by
      change q x∈(B.room i:Set Q) ∧ h<B.depth i (q x)
      rw [read i,dep i]
      exact ⟨hx.1,high⟩
    exact interior_mono s (vo.interior_eq.symm ▸ xV)
  have seam(x:D)(hx:x∈C)(z:d x.val.2=0):(e i (q x)).1=c i:=by
    obtain ⟨j,jx,jc⟩:=(X.zeroSection (q x) x.val.2.property).mp z
    by_cases ji:i=j
    · subst j;exact jc
    · exact ((Set.disjoint_left.mp (finite ji)) hx.1 jx).elim
  refine ⟨cc.isCompact,inside,fun x hx z=>inside x hx ((seam x hx z).symm ▸ strict),?_⟩
  intro x hx front
  have val:(e i (q x)).1=h:=le_antisymm (by
    apply le_of_not_gt
    intro g
    exact front.2 (inside x hx g)) hx.2
  have dp:0<d x.val.2:=by
    apply lt_of_le_of_ne (X.rangeRadius (q x)).1
    intro bad
    have r:=seam x hx bad.symm
    rw [val] at r
    exact strict.ne r
  have et:(e i (q x))∈(e i).target:=(e i).map_source hx.1
  have pair:(h,(e i (q x)).2)=e i (q x):=Prod.ext val.symm rfl
  exact ⟨val,dp,(e i (q x)).2,pair.symm ▸ et,
    ((e i).left_inv hx.1).symm.trans (congrArg (e i).symm pair).symm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_signed_comparison_slab_ends_only_on_its_own_original_reference_depth_never_on_its_join
