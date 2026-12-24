import C30RTod5ThePhysicalLogCollarRosterProducesOneMatchedOriginalClockAndTheSameRestReceiptR6
import C30RTod5TheSameHarmonicZeroClockMeetsEveryTrueOriginalAFLogTailR2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section

/-- Each real end may enter only where its physical clock estimates
already hold. The complement grows by compact slabs of the existing
end charts, with depth and the old physical branch unchanged. -/
def ActualGraphNativeLogClockCollars.retainFromActualDepths
    {Q I : Type*} [TopologicalSpace Q] [Finite I]
    (C : ActualGraphNativeLogClockCollars Q I) (a : I→ℝ) (A : ∀ i,C.start i≤a i) :
    ActualGraphNativeLogClockCollars Q I where
  room i := C.above i (a i)
  depth := C.depth
  start i := a i+1
  continuousDepth i := (C.continuousDepth i).mono inter_subset_left
  separate i j h := (C.separate i j h).mono inter_subset_left inter_subset_left
  closedHigh i b B := by
    have old : C.start i≤b := (A i).trans ((le_add_of_nonneg_right zero_le_one).trans B)
    have eq : (C.above i (a i) : Set Q)∩(C.depth i) ⁻¹' Ici b=
        (C.room i : Set Q)∩(C.depth i) ⁻¹' Ici b := by
      ext q
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,(lt_add_one (a i)).trans_le (B.trans h.2)⟩,h.2⟩⟩
    rw [eq]
    exact C.closedHigh i b old
  compactSlab i b B := by
    have old : C.start i≤b := (A i).trans ((le_add_of_nonneg_right zero_le_one).trans B)
    have eq : (C.above i (a i) : Set Q)∩(C.depth i) ⁻¹' Icc (a i+1) b=
        ((C.room i : Set Q)∩(C.depth i) ⁻¹' Icc (C.start i) b)∩
          ((C.room i : Set Q)∩(C.depth i) ⁻¹' Ici (a i+1)) := by
      ext q
      constructor
      · intro h
        exact ⟨⟨h.1.1,(A i).trans ((le_add_of_nonneg_right zero_le_one).trans h.2.1),h.2.2⟩,
          ⟨h.1.1,h.2.1⟩⟩
      · intro h
        exact ⟨⟨h.1.1,(lt_add_one (a i)).trans_le h.2.2⟩,h.2.2,h.1.2.2⟩
    rw [eq]
    exact (C.compactSlab i b old).inter_right
      (C.closedHigh i (a i+1) ((A i).trans (le_add_of_nonneg_right zero_le_one)))
  initialComplement := by
    let W := (⋃ i,(C.above i (a i+1) : Set Q))ᶜ
    let S (i : I) := (C.room i : Set Q)∩(C.depth i) ⁻¹' Icc (C.start i) (a i+1)
    have eq : (⋃ i,(C.above i (a i) : Set Q)∩(C.depth i) ⁻¹' Ioi (a i+1))ᶜ=W := by
      congr 1
      ext q
      constructor
      · intro h
        obtain ⟨i,Y⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨i,Y.1.1,Y.2⟩
      · intro h
        obtain ⟨i,Y⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨i,⟨Y.1,(lt_add_one (a i)).trans Y.2⟩,Y.2⟩
    rw [eq]
    have Sc : IsCompact (⋃ i,S i) := isCompact_iUnion
      (fun i=>C.compactSlab i _ ((A i).trans (le_add_of_nonneg_right zero_le_one)))
    refine (C.initialComplement.union Sc).of_isClosed_subset
      ((isOpen_iUnion (fun i=>(C.above i (a i+1)).isOpen)).isClosed_compl) ?_
    intro q X
    by_cases h : q∈⋃ i,(C.above i (C.start i) : Set Q)
    · obtain ⟨i,Y⟩ := mem_iUnion.mp h
      have d : C.depth i q≤a i+1 := le_of_not_gt
        (fun z=>X (mem_iUnion.mpr ⟨i,Y.1,z⟩))
      exact Or.inr (mem_iUnion.mpr ⟨i,Y.1,Y.2.le,d⟩)
    · exact Or.inl h

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
variable {I : Type*} [Finite I]

/-- On a true saturated end a local physical clock comes with the
two measured prices in one actual frame. The orbit depth read and
the affine stationary time are kept literally unchanged. -/
structure C30RTod5ActualDeepEndClock (D : RestActualOriginalPhysicalEndReceipt H τ)
    (U : Set (OrbitSpace H.flow H.outside)) (depth : OrbitSpace H.flow H.outside→ℝ) where
  t : M→ℝ
  ell : M→ℝ
  tS : ContMDiffOn STModel RModel ∞ t (c30rTod5ActualPhysicalSaturation D U)
  ellS : ContMDiffOn STModel RModel ∞ ell (c30rTod5ActualPhysicalSaturation D U)
  readEll : ∀ p : H.actualOutsideOpen,(D.product.symm p).2∈U→ell p.val=depth (D.product.symm p).2
  affine : ∀ (p : H.actualOutsideOpen),(D.product.symm p).2∈U→∀ s : ℝ,t (H.flow.eval s p.val)=s+t p.val
  future : ∀ p,p∈c30rTod5ActualPhysicalSaturation D U→∀ v : TVec p,FutureCausal H.g H.timeDirection p v→
    0<actualStationaryRealTangent (mfderiv STModel RModel t p v)
  c : ℝ
  k : ℝ
  cp : 0<c
  kp : 0<k
  frame : ∀ p,p∈c30rTod5ActualPhysicalSaturation D U→
    ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let T := fderiv ℝ (actualGraphWriteOwnEndClock p L t) 0
      let R := fderiv ℝ (actualGraphWriteOwnEndClock p L ell) 0
      Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p L ∧ ‖R‖≤k*‖T‖

/-- Start from the real counted end clock cover, with each physical
clock measured only sufficiently deep on its own end. On the
outer end the time is the original harmonic receipt's time; the
same raw-to-harmonic cofinality then pays all its zero-time
conditions, even after narrowing the actual collars. The outcome
is one smooth temporal time and the same re-centered ADM receipt. -/
theorem c30rTod5_the_same_late_physical_end_clocks_and_original_AF_read_produce_one_actual_global_matched_rest_product
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
    (r : ℝ) (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (source : e.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖})
    (read : ∀ u:H.FarLabel,r<‖u.val‖→(e (H.actualTailQuotient u)).1=Real.log ‖u.val‖)
    (room : (C.room none : Set (OrbitSpace H.flow H.outside))=e.source)
    (depth : ∀ q,C.depth none q=(e q).1)
    (a : Option I→ℝ) (A : ∀ i,C.start i≤a i)
    (E : ∀ i,C30RTod5ActualDeepEndClock D (C.above i (a i)) (C.depth i))
    (outer : ∀ p : H.actualOutsideOpen,(D.product.symm p).2∈C.above none (a none)→
      (E none).t p.val=(D.product.symm p).1)
    (v : SpaceModel) (vR : H.R<‖v‖) :
    ∃ (N : RestActualOriginalPhysicalEndReceipt H τ) (T : M→ℝ) (start : Option I→ℝ),
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀ p∈H.outside,∀ w : TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
      (∀ p : H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      (∀ i p,H.actualOrbitProjection p∈C.above i (max (a i) (start i))→T=ᶠ[𝓝 p.val] (E i).t) ∧
      N.a=D.a ∧ N.m=D.m ∧ N.electric=D.electric ∧ N.magnetic=D.magnetic ∧ N.twist=D.twist ∧
      (∀ z,N.A.inverseChart z=D.A.inverseChart z) := by
  let J := C.retainFromActualDepths a A
  let F : C30RTod5ActualLogCollarClockInputs D J :=
    { t := fun i=>(E i).t, ell := fun i=>(E i).ell
      tS := fun i=>(E i).tS, ellS := fun i=>(E i).ellS
      readEll := fun i=>(E i).readEll, affine := fun i=>(E i).affine
      future := fun i=>(E i).future
      c := fun i=>(E i).c, k := fun i=>(E i).k
      cp := fun i=>(E i).cp, kp := fun i=>(E i).kp
      physicalFrame := fun i=>(E i).frame }
  have far (b : ℝ) : ∃ R : ℝ,∀ y : SpaceModel,R<‖y‖→
      ∃ p : H.actualOutsideOpen,
        p.val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) ∧
        (D.product.symm p).2∈J.above none b ∧ F.t none p.val=0 := by
    obtain ⟨R,Z⟩ := c30rTod5_each_deep_original_AF_log_tail_contains_the_literal_zero_time_harmonic_events_of_the_same_receipt
      D r e source read (max (a none) b)
    refine ⟨R,?_⟩
    intro y Y
    obtain ⟨u,loc,deep,old,zero⟩ := Z y Y
    let q := H.actualTailQuotient u
    let p := D.product (0,q)
    have qp : D.product.symm p=(0,q) := D.product.symm_apply_apply _
    have d : max (a none) b<C.depth none q := by rw [depth]; exact deep
    have actual : q∈C.above none (a none) := ⟨room.symm ▸ loc,(le_max_left _ _).trans_lt d⟩
    have inRoom : (D.product.symm p).2∈C.above none (a none) := by rw [qp]; exact actual
    have z : F.t none p.val=0 := by
      change (E none).t p.val=0
      rw [outer p inRoom]
      exact zero
    refine ⟨p,old,?_,z⟩
    rw [qp]
    exact ⟨actual,(le_max_right _ _).trans_lt d⟩
  obtain ⟨N,T,b,TS,pos,prod,matchEnd,na,nm,ne,nB,nk,inv⟩ :=
    F.rebases_the_same_original_rest_receipt_to_the_matched_temporal_time D J v vR none far
  refine ⟨N,T,b,TS,pos,prod,?_,na,nm,ne,nB,nk,inv⟩
  intro i p h
  let q := H.actualOrbitProjection p
  have D : max (a i) (b i)<C.depth i q := h.2
  have L : a i<C.depth i q := (le_max_left _ _).trans_lt D
  have R : b i<C.depth i q := (le_max_right _ _).trans_lt D
  have qJ : q∈J.above i (b i) := by
    change q∈C.above i (a i) ∧ b i<C.depth i q
    exact ⟨⟨h.1,L⟩,R⟩
  exact matchEnd i p qJ

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_late_physical_end_clocks_and_original_AF_read_produce_one_actual_global_matched_rest_product
