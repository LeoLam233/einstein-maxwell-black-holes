import C30RTod5OriginalHarmonicReceiptWithItsTrueMatchedClock
import TOD4_TOD5_GRAPH_ACTUAL_ONE_ORIGINAL_TEMPORAL_CLOCK_ON_THE_FULL_STATIONARY_PRODUCT_MATCHES_ALL_TRUE_END_TIMES_BEFORE_ANY_MAXIMAL_FILLING_R10

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rTod5ActualPhysicalSaturation (D : RestActualOriginalPhysicalEndReceipt H τ)
    (U : Set (OrbitSpace H.flow H.outside)) : Set M :=
  (Subtype.val : H.actualOutsideOpen→M) '' ((fun p : H.actualOutsideOpen=>(D.product.symm p).2) ⁻¹' U)

theorem c30rTod5_actual_saturation_of_an_open_orbit_room_is_open
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {U : Set (OrbitSpace H.flow H.outside)} (Uo : IsOpen U) :
    IsOpen (c30rTod5ActualPhysicalSaturation D U) := by
  letI := H.actualOrbitChartedSpace
  exact H.actualOutside_isOpen.isOpenMap_subtype_val _
    (Uo.preimage (continuous_snd.comp D.productInverseSmooth.continuous))

variable {I : Type*} [Finite I]

/-- Local geometry of the SAME physical end roster: the time
normalized by the original T, the physical derivative of the very
same collar depth, and its true scaled aperture and relative radius
bound. The cut levels, global time, transition offsets and core
clock are not input. -/
structure C30RTod5ActualLogCollarClockInputs
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I) where
  t : I→M→ℝ
  ell : I→M→ℝ
  tS : ∀ i,ContMDiffOn STModel RModel ∞ (t i) (c30rTod5ActualPhysicalSaturation D (C.room i))
  ellS : ∀ i,ContMDiffOn STModel RModel ∞ (ell i) (c30rTod5ActualPhysicalSaturation D (C.room i))
  readEll : ∀ i (p : H.actualOutsideOpen),(D.product.symm p).2∈C.room i→
    ell i p.val=C.depth i (D.product.symm p).2
  affine : ∀ i (p : H.actualOutsideOpen),(D.product.symm p).2∈C.room i→
    ∀ s : ℝ,t i (H.flow.eval s p.val)=s+t i p.val
  future : ∀ i p,p∈c30rTod5ActualPhysicalSaturation D (C.room i)→
    ∀ v : TVec p,FutureCausal H.g H.timeDirection p v→
    0<actualStationaryRealTangent (mfderiv STModel RModel (t i) p v)
  c : I→ℝ
  k : I→ℝ
  cp : ∀ i,0<c i
  kp : ∀ i,0<k i
  physicalFrame : ∀ i p,p∈c30rTod5ActualPhysicalSaturation D (C.room i)→
    ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let T := fderiv ℝ (actualGraphWriteOwnEndClock p L (t i)) 0
      let R := fderiv ℝ (actualGraphWriteOwnEndClock p L (ell i)) 0
      Metric.ball T (c i*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p L ∧ ‖R‖≤k i*‖T‖

/-- Use the already verified C30R matching theorem at the genuine
physical end roster. Its resulting temporal product is EXACTLY the
new product of the same original harmonic and ADM receipt. All
preserved Ernst primitives and deep-end time germs refer to those
original physical points. No second matching construction is used. -/
theorem C30RTod5ActualLogCollarClockInputs.rebases_the_same_original_rest_receipt_to_the_matched_temporal_time
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (C : ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)
    (F : C30RTod5ActualLogCollarClockInputs D C)
    (v : SpaceModel) (vR : H.R<‖v‖) (AF : I)
    (af : ∀ r : ℝ,∃ S : ℝ,∀ y : SpaceModel,S<‖y‖→
      ∃ p : H.actualOutsideOpen,
        p.val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) ∧
        (D.product.symm p).2∈C.above AF r ∧ F.t AF p.val=0) :
    ∃ (N : RestActualOriginalPhysicalEndReceipt H τ) (T : M→ℝ) (start : I→ℝ),
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀ p∈H.outside,∀ w : TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
      (∀ p : H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      (∀ i p,H.actualOrbitProjection p∈C.above i (start i)→T=ᶠ[𝓝 p.val] F.t i) ∧
      N.a=D.a ∧ N.m=D.m ∧ N.electric=D.electric ∧ N.magnetic=D.magnetic ∧ N.twist=D.twist ∧
      (∀ z,N.A.inverseChart z=D.A.inverseChart z) := by
  letI : T2Space M := H.hausdorff
  letI : SecondCountableTopology M := H.secondCountable
  letI := H.actualOrbitChartedSpace
  have orb (p : H.actualOutsideOpen) : H.actualOrbitProjection p=(D.product.symm p).2 := by
    have O := D.orbit (D.product.symm p).1 (D.product.symm p).2
    rwa [Prod.mk.eta,D.product.apply_symm_apply] at O
  have point (i : I) (p : H.actualOutsideOpen) (P : H.actualOrbitProjection p∈C.room i) :
      p.val∈c30rTod5ActualPhysicalSaturation D (C.room i) := by
    have Q : (D.product.symm p).2∈C.room i := by
      rw [←orb p]
      exact P
    exact ⟨p,Q,rfl⟩
  have openRoom (i : I) : IsOpen (c30rTod5ActualPhysicalSaturation D (C.room i)) :=
    c30rTod5_actual_saturation_of_an_open_orbit_room_is_open D (C.room i).isOpen
  obtain ⟨T,E,start,TS,_ES,_EIS,Eread,flow,Tpos,deep⟩ :=
    H.actualGraph_the_original_physical_end_atlas_and_one_fixed_far_line_give_one_global_temporal_stationary_product
      v vR C F.t F.ell
      (fun i p P=>(F.tS i).contMDiffAt ((openRoom i).mem_nhds (point i p P)))
      (fun i p P=>(F.ellS i).contMDiffAt ((openRoom i).mem_nhds (point i p P)))
      (fun i p P=>(F.readEll i p (orb p ▸ P)).trans (congrArg (C.depth i) (orb p).symm))
      (fun i p P=>F.affine i p (orb p ▸ P))
      (fun i p P=>F.future i p.val (point i p P))
      (fun i=>⟨F.c i,F.cp i,F.k i,F.kp i,fun p P=>F.physicalFrame i p.val (point i p P)⟩)
  have Φ (p : H.actualOutsideOpen) (s : ℝ) : T (H.flow.eval s p.val)=s+T p.val := by
    let x := E p
    let q : H.actualOutsideOpen := E.symm (s+x.1,x.2)
    have qv : q.val=H.flow.eval s p.val := by
      calc
        _ = H.flow.eval (s+x.1) (E.symm (0,x.2)).val := flow _ _
        _ = H.flow.eval s (H.flow.eval x.1 (E.symm (0,x.2)).val) := by rw [H.flow.add]
        _ = H.flow.eval s (E.symm x).val := congrArg (H.flow.eval s) (flow x.1 x.2).symm
        _ = H.flow.eval s p.val := by rw [show E.symm x=p from E.symm_apply_apply p]
    have k : (E q).1=s+x.1 := congrArg Prod.fst (E.apply_symm_apply (s+x.1,x.2))
    rw [←qv,←show (E q).1=T q.val from congrArg Prod.fst (Eread q),k]
    exact congrArg (s+·) (congrArg Prod.fst (Eread p))
  obtain ⟨r,far⟩ := af (start AF)
  have zero (y : SpaceModel) (Y : r<‖y‖) :
      T (restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))=0 := by
    obtain ⟨p,q,P,Z⟩ := far y Y
    rw [←q,(deep AF p ((orb p).symm ▸ P)).eq_of_nhds,Z]
  obtain ⟨N,a,m,e,b,k,inv,_,chart,_⟩ :=
    c30rTod5_the_actual_matched_clock_rebases_the_same_original_harmonic_and_stationary_receipt D T TS Φ r zero
  have productRead (p : H.actualOutsideOpen) :
      N.product.symm p=(T p.val,H.actualOrbitProjection p) := by
    let z := N.product.symm p
    have P : N.product (z.1,z.2)=p := N.product.apply_symm_apply p
    have t₁ : z.1=T p.val := by rw [←chart z.1 z.2,P]
    have t₂ : z.2=H.actualOrbitProjection p := by rw [←N.orbit z.1 z.2,P]
    exact Prod.ext t₁ t₂
  exact ⟨N,T,start,TS,fun p P=>Tpos ⟨p,P⟩,productRead,deep,a,m,e,b,k,inv⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5ActualLogCollarClockInputs.rebases_the_same_original_rest_receipt_to_the_matched_temporal_time
