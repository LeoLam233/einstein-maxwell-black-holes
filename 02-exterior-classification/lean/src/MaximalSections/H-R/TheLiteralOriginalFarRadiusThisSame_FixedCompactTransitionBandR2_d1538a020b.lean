import C30RTod5TheSameSolvedOldExteriorHeightChoosesItsOwnSmoothPaddedTestBetweenTwoFixedGenuinePhysicalTailsR2
import C30RTod5TheActualSignedFilledEndHasOnlyItsTwoOriginalReferenceSpheresAsPossibleComparisonBoundary

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I Y:Type*}[TopologicalSpace Q][TopologicalSpace Y]

/-- The height cutoff on the actual double is supported in the
same genuine outer label, and its transition reads only a fixed
compact set of the original quotient before any late cut is
chosen. Its inner and outer radii are the literal harmonic norm. -/
theorem c30rTod5_the_read_harmonic_radius_and_the_same_actual_log_end_own_their_open_closed_and_fixed_compact_cutoff_sets
    (C:ActualGraphNativeLogClockCollars Q I)(i:I)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Q SpaceModel)
    (eq:(C.room i:Set Q)=e.source)(depth:C.depth i=fun q=>(e q).1)
    (src:e.source⊆k.source)(log:∀q∈e.source,(e q).1=Real.log ‖k q‖)
    (B a b:ℝ)(Bp:0<B)(aB:B<a)(ab:a<b)
    (positive:∀q∈e.source,0<‖k q‖)
    (hc:C.start i≤Real.log b)
    (cofinal:∀x:SpaceModel,B<‖x‖→x∈k.target)
    {X:Type*}[TopologicalSpace X](q:X→Q)(qc:Continuous q):
    let O:Set X:={x|q x∈e.source ∧ a<‖k (q x)‖}
    let K:Set X:={x|q x∈e.source ∧ b≤‖k (q x)‖}
    IsOpen O ∧ IsClosed K ∧ K⊆O ∧
      ∃A:Set Q,IsCompact A ∧ ∀x∈O\K,q x∈A:=by
  intro O K
  let B₀:Set SpaceModel:={y|a≤‖y‖ ∧ ‖y‖≤b}
  have BA:IsClosed B₀:=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have Bc:IsCompact B₀:=
    (isCompact_closedBall (0:SpaceModel) b).of_isClosed_subset BA (fun y hy=>by rw [mem_closedBall,dist_zero_right];exact hy.2)
  have bt:B₀⊆k.target:=fun y hy=>cofinal _ (aB.trans_le hy.1)
  let A:=k.symm '' B₀
  have Ac:IsCompact A:=Bc.image_of_continuousOn (k.continuousOn_symm.mono bt)
  have Oo:IsOpen O:=by
    have E:IsOpen {y:SpaceModel|a<‖y‖}:=isOpen_lt continuous_const continuous_norm
    exact ((k.continuousOn.mono src).isOpen_inter_preimage e.open_source E).preimage qc
  have bp:0<b:=(Bp.trans aB).trans ab
  have Kc:IsClosed K:=by
    have eK:K=q⁻¹' ((C.room i:Set Q)∩(C.depth i)⁻¹' Ici (Real.log b)):=by
      ext x
      rw [eq,depth]
      constructor
      · intro hx
        refine ⟨hx.1,?_⟩
        change Real.log b≤(e (q x)).1
        rw [log (q x) hx.1]
        exact Real.log_le_log bp hx.2
      · intro h
        change q x∈e.source ∧ Real.log b≤(e (q x)).1 at h
        rw [log (q x) h.1] at h
        exact ⟨h.1,(Real.log_le_log_iff bp (positive _ h.1)).mp h.2⟩
    rw [eK]
    exact (C.closedHigh i (Real.log b) hc).preimage qc
  refine ⟨Oo,Kc,fun x hx=>⟨hx.1,ab.trans_le hx.2⟩,A,Ac,?_⟩
  intro x hx
  have hb:‖k (q x)‖≤b:=le_of_lt (lt_of_not_ge (fun h=>hx.2 ⟨hx.1.1,h⟩))
  exact ⟨k (q x),⟨hx.1.2.le,hb⟩,k.left_inv (src hx.1.1)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_read_harmonic_radius_and_the_same_actual_log_end_own_their_open_closed_and_fixed_compact_cutoff_sets
