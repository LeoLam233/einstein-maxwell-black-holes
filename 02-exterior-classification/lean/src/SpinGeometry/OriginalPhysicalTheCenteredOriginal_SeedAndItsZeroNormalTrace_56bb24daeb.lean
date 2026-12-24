import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteGraphAndTrueCutoffPopulateItsNativeInwardSeedFromTheOriginalFourPhysicalFields
import C30RSeatSpin.OriginalPhysicalOneTrueSignedFiniteRoomGetsItsInwardSeedFromTheActualCenteredGaussRowsAndTheSameSpinHand
import C30RSeatSpin.OriginalPhysicalTheSameCenterRegisteredSignedInwardSeedPaysItsActualAllChartGaussComparisonR2

/-! The same odd finite physical graph supplies the zero normal
trace of the smooth inward seed built from its centered original
Gauss readings. There is no independent choice of fields or of
overlap registration at any original receiving chart. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Matrix Tod4 RestHarmonic SpinClifford PairedGeometry SwitchedFlux ChartCovariance EMClassification.C30RSeatEnds
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] {A : ActualSpatialMetricAtlas M}

theorem the_actual_odd_finite_seam_uses_only_its_centered_original_Gauss_reads_and_retains_the_same_native_seed_when_its_normal_trace_is_zero
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (Cut : ActualPhysicalSphericalSeamNormalCover M I U)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (Fspin : ActualC30RMarkedSpinLift A) (hand : M→ℝ)
    (unit : ∀p,hand p=1 ∨ hand p= -1)
    (mark : ∀p y,y∈(A.chart p).target→Fspin.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y))
    (symA : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (posA : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (p : M) (W : Set SpaceModel) (Wo : IsOpen W) (Wp : A.chart p p∈W) (Wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (Ts : ContDiffOn ℝ ∞ T₀ W)
    (B Ω : SpatialCov2) (b : SpaceModel→Tangent)
    (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) W)
    (Ωs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) W)
    (bs : ∀ i,ContDiffOn ℝ ∞ (fun y=>b y i) W)
    (Balt : ∀y∈W,∀i j,B y i j= -B y j i) :
    let C := A.restrictOpen U Uo
    let h := A.metric p
    let x := A.chart p p
    let ℓ := fderiv ℝ (Cut.signed∘(A.chart p).symm) x
    let ZE := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ ((h y)⁻¹ *ᵥ b y))
    (∀u : U,u.val∈(A.chart p).source→A.chart p u.val∈W→
      let a := A.chart u.val u.val
      let c := A.chart p u.val
      let L := actualSpatialJacobian (A.transition u.val p) a
      let k := C.metric u a
      T₀ c=t u.val ∧
      (∀i,E.vector u a i=hand u.val*restActualSpatialCyclicDensity (L.transpose*B c*L) i/
        actualHorizontalChartDensity (C.metric u) a) ∧
      (Z.vector u a).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω c*L) *ᵥ (k⁻¹ *ᵥ (L.transpose *ᵥ b c)))) →
    (p∉U → t p=0 ∧ T₀ x=0 ∧ Cut.signed p=0 ∧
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
        (∀i,b x i=κ*M₀ T (J (endUnitAxis i))) ∧
        ∀i j,Ω x i j=∑ k : Ix4,c k*G k (L (endUnitAxis i)) (L (endUnitAxis j))) →
    ∃ seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p,
      seed.W=W ∧ seed.t₀=T₀ ∧ seed.Z₀=ZE ∧
      (p∉U→ t p=0 ∧ seed.t₀ x=t p ∧ ℓ (WithLp.toLp 2 (seed.Z₀ x))=0) := by
  intro C h x ℓ ZE centered face
  obtain ⟨seed,sw,st,sE,sZ⟩ :=
    the_same_actual_finite_comparison_room_builds_its_smooth_native_inward_currents_from_the_original_centered_Gauss_rows_and_the_same_measured_spin_hand
      U Uo t E Z Fspin hand unit mark symA posA p W Wo Wp Wt T₀ Ts B Ω b Bs Ωs bs Balt centered
  have reg := the_same_center_registered_signed_inward_seed_reads_all_of_its_actual_overlap_Gauss_slots
      U Uo t E Z Fspin hand unit mark symA posA p W Wt T₀ B Ω b Balt seed sw st sE sZ
  obtain ⟨traceSeed,_,ot,oZ,zero⟩ :=
    the_actual_odd_finite_seam_uses_its_own_cutoff_and_unchanged_four_physical_fields_to_supply_the_native_weak_inward_seed
      U Uo t Cut E Z p W Wo Wp Wt T₀ Ts B Ω b (hand p) Bs Ωs bs Balt reg face
  refine ⟨seed,sw,st,sZ,?_⟩
  intro out
  have tSame : seed.t₀=traceSeed.t₀ := st.trans ot.symm
  have zSame : seed.Z₀=traceSeed.Z₀ := sZ.trans oZ.symm
  rw [tSame,zSame]
  exact zero out

#print axioms the_actual_odd_finite_seam_uses_only_its_centered_original_Gauss_reads_and_retains_the_same_native_seed_when_its_normal_trace_is_zero
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
