import C30RSeatSpin.OriginalPhysicalTheCenteredOriginalGaussFieldsAndItsSameOddFiniteCutGiveOneInwardSeedAndItsZeroNormalTrace
import C30RSeatSpin.OriginalPhysicalTheSamePositiveGaussBookSuppliesTheCenteredInwardReadingOfItsActualSignedFiniteWriterR2

/-! At a true compact face, the signed local physical graph supplies
the inward condition of the original measured double directly. Its
positive currents are literally the original Gauss book, and a single
original Spin coframe hand is retained on both sides. The chosen seed
has the original threshold and zero normal trace at the fixed seam. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic Recovery ChartCovariance PairedGeometry SwitchedFlux EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {M Q X I : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q] [ChartedSpace SpaceModel X]
  {A : ActualSpatialMetricAtlas X} {D : Set M}

set_option maxRecDepth 7200 in
set_option maxHeartbeats 11000000 in
theorem the_same_actual_positive_Gauss_book_and_its_own_odd_signed_finite_graph_pay_the_original_measured_Dirac_inward_seed_at_that_unchanged_zero_face
    (U : Set X) (uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (C : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection C D)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U uo e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (t mark : Q→ℝ) (hand : X→ℝ) (markRead : ∀u : U,hand u.val=mark (e u))
    (E Z : RestActualSpatialDivergenceField C)
    (β Ω : MetricField M) (b : (z:M)→TVec z→L[ℝ]ℝ)
    (electric : ∀q i,E.vector q (C.chart q q) i=mark q*
      restActualSpatialCyclicDensity (P.nativeForm β q (C.chart q q)) i/actualHorizontalChartDensity (C.metric q) (C.chart q q))
    (rotation : Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b)
    (cf : ∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source)
    (cb : ∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)
    (Fspin : ActualC30RMarkedSpinLift A)
    (unit : ∀p,hand p=1 ∨ hand p= -1)
    (spin : ∀p y,y∈(A.chart p).target→Fspin.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y))
    (symA : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (posA : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (Cut : ActualPhysicalSphericalSeamNormalCover X I U)
    (p : X) (out : p∉U)
    (W : Set SpaceModel) (wo : IsOpen W) (wp : A.chart p p∈W) (wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (B Γ : SpatialCov2) (s : SpaceModel→Tangent)
    (ts : ContDiffOn ℝ ∞ T₀ W)
    (bs : ∀i j,ContDiffOn ℝ ∞ (fun y=>B y i j) W)
    (γs : ∀i j,ContDiffOn ℝ ∞ (fun y=>Γ y i j) W)
    (ss : ∀i,ContDiffOn ℝ ∞ (fun y=>s y i) W)
    (alt : ∀y∈W,∀i j,B y i j= -B y j i) :
    let h := A.metric p
    let x := A.chart p p
    let ℓ := fderiv ℝ (Cut.signed∘(A.chart p).symm) x
    let I₀ := ActualSpatialMetricAtlas.restrictOpenInclusion U uo
    let k := (e.symm.toOpenPartialHomeomorph.trans I₀).trans (A.chart p)
    let Φ := P.lift ∘ k.symm
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    let T := actualSpinThresholdFromItsOneOriginalGaussBook e t
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    (∀z∈W∩k.target,T₀ z=t (k.symm z) ∧
      restMassActualNativeSpatialSectionPull Φ β z=B z ∧
      restMassActualNativeSpatialSectionPull Φ Ω z=Γ z ∧
      (fun i : Ix3=>b (Φ z) (mfderiv NativeSpaceModel STModel Φ z (endUnitAxis i)))=s z) →
    (T₀ x=0 ∧ Cut.signed p=0 ∧
      ∃ (j : I) (W₀ : Set SpaceModel) (d : ℝ) (w : SpaceModel→ℝ)
        (Q : SpaceTimeModel≃L[ℝ]SpaceTimeModel) (g Fraw Kraw : Cov2)
        (z : SpaceTimeModel) (hand : ℝ) (T : SpaceTimeModel) (D lam κ : ℝ) (c : Ix4→ℝ),
        let G : Ix4→ChartBilinear :=
          ![chartB Fraw z,chartB (writtenFixedHodge g Fraw hand) z,chartB Kraw z,
            chartB (writtenFixedHodge g Kraw hand) z]
        let J := Q.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x)
        let M₀ := actualNativeFiniteFaceRankMetric (chartB g z) T D lam
        let L := (actualNativeFiniteFaceTangentialRank (chartB g z) T lam).comp J
        IsOpen W₀ ∧ x∈W₀ ∧ 0<d ∧
        (∀y∈W₀,(A.chart p).symm y∈Cut.O j ∧ Cut.t j ((A.chart p).symm y)=d*y 0) ∧
        (∀v,w (actualGraphFaceReflect v)= -w v) ∧ DifferentiableAt ℝ w x ∧
        (∀v : SpaceTimeModel,(Q v 0=0 ∧ Q v 1=0)↔v 0=0 ∧ v 1=0) ∧
        (hand=1 ∨ hand= -1) ∧ c30rTod6ActualTensorIsSplit (g z) ∧
        (∀v : SpaceTimeModel,v 0=0→ v 1=0→ v≠0→0<chartB g z v v) ∧
        c30rTod6PhysicalEndMixedRows g Fraw Kraw z ∧ T 0=0 ∧ T 1=0 ∧
        0<D ∧ 1+lam*chartB g z T T≠0 ∧ (∀a b,chartB g z a b=chartB g z b a) ∧
        h x=actualNativeFiniteFaceGram M₀ (fun i=>J (endUnitAxis i)) ∧
        (∀ v : SpaceModel,v≠0→0<M₀ (J v) (J v)) ∧
        (∀i,s x i=κ*M₀ T (J (endUnitAxis i))) ∧
        ∀i j,Γ x i j=∑ k : Ix4,c k*G k (L (endUnitAxis i)) (L (endUnitAxis j))) →
    ∃ seed : ActualFixedOriginalPhysicalInwardRoomSeed A U uo T E' Z' p,
      seed.W=W ∧ seed.t₀=T₀ ∧ seed.Z₀=(fun y=>(h y)⁻¹ *ᵥ (Γ y *ᵥ ((h y)⁻¹ *ᵥ s y))) ∧
      T p=0 ∧ seed.t₀ x=T p ∧ ℓ (WithLp.toLp 2 (seed.Z₀ x))=0 := by
  intro h x ℓ I₀ k Φ E' Z' T kf kb rows face
  obtain ⟨off,center⟩ :=
    the_same_open_half_Gauss_fields_supply_the_native_centered_inward_seed_registration_without_any_separate_measured_currents
      U uo e C P chart gram t mark hand markRead E Z β Ω b electric rotation cf cb p W T₀ B Γ s kf kb rows
  obtain ⟨seed,sw,st,sz,zero⟩ :=
    the_actual_odd_finite_seam_uses_only_its_centered_original_Gauss_reads_and_retains_the_same_native_seed_when_its_normal_trace_is_zero
      U uo T Cut E' Z' Fspin hand unit spin symA posA p W wo wp wt T₀ ts B Γ s bs γs ss alt
      center (fun hp=>⟨off p hp,face⟩)
  exact ⟨seed,sw,st,sz,zero out⟩

#print axioms the_same_actual_positive_Gauss_book_and_its_own_odd_signed_finite_graph_pay_the_original_measured_Dirac_inward_seed_at_that_unchanged_zero_face
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
