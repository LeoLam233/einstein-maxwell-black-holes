import C30RSeatSpin.OriginalPhysicalTheSameFiniteReflectingRoomSuppliesItsNativeInwardSeedAndItsZeroOriginalSeamFluxR3
import C30RSeatSpin.OriginalPhysicalTheExactFiniteCutoffDifferentialOwnsTheTrueScreenAndItsOriginalFourMixedRowsR2

/-! Construct the actual compact inward seed using the original signed
cutoff and the very same odd physical graph. The stationary shift is
not separately assumed tangential and the four mixed rows are the
literal physical Faraday, dual, Komar and dual Komar fields. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Matrix Tod4 RestHarmonic SpinClifford PairedGeometry SwitchedFlux ChartCovariance EMClassification.C30RSeatEnds
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] {A : ActualSpatialMetricAtlas M}

theorem the_actual_odd_finite_seam_uses_its_own_cutoff_and_unchanged_four_physical_fields_to_supply_the_native_weak_inward_seed
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (Cut : ActualPhysicalSphericalSeamNormalCover M I U)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (W : Set SpaceModel) (Wo : IsOpen W) (Wp : A.chart p p∈W) (Wt : W⊆(A.chart p).target)
    (T₀ : SpaceModel→ℝ) (Ts : ContDiffOn ℝ ∞ T₀ W)
    (B Ω : SpatialCov2) (b : SpaceModel→Tangent) (ε : ℝ)
    (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) W)
    (Ωs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>Ω y i j) W)
    (bs : ∀ i,ContDiffOn ℝ ∞ (fun y=>b y i) W)
    (Balt : ∀y∈W,∀i j,B y i j= -B y j i) :
    let C := A.restrictOpen U Uo
    let h := A.metric p
    let x := A.chart p p
    let ℓ := fderiv ℝ (Cut.signed∘(A.chart p).symm) x
    let ZE := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ ((h y)⁻¹ *ᵥ b y))
    (∀ u : U,∀ y,y∈(C.chart u).target→
      let F := A.transition u.val p
      let L := actualSpatialJacobian F y
      (A.chart u.val).symm y∈(A.chart p).source→F y∈W→
      let k := C.metric u y
      T₀ (F y)=t ((C.chart u).symm y).val ∧
      (∃ ε₀ : ℝ,ε₀*L.det=ε*|L.det| ∧
        ∀ i,E.vector u y i=ε₀*restActualSpatialCyclicDensity (L.transpose*B (F y)*L) i/
          actualHorizontalChartDensity (C.metric u) y) ∧
      (Z.vector u y).ofLp=k⁻¹ *ᵥ ((L.transpose*Ω (F y)*L) *ᵥ (k⁻¹ *ᵥ (L.transpose *ᵥ b (F y))))) →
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
  intro C h x ℓ ZE registered face
  apply the_same_actual_finite_reflecting_room_constructs_its_original_inward_seed_and_zero_seam_trace_using_the_canonical_physical_Gram
    U Uo t Cut.signed E Z p W Wo Wp Wt T₀ Ts B Ω b ε Bs Ωs bs Balt registered
  intro out
  obtain ⟨tz,Tz,sz,j,W₀,d,w,Q,g,Fr,Kr,z,hand,T,D,lam,κ,c,wo,xw,dp,geom,par,dw,axes,
    unit,split,sp,four,t0,t1,Dp,den,sym,gram,pos,bc,form⟩ := face out
  let J := Q.toContinuousLinearMap.comp (fderiv ℝ (actualStationaryGraphWrittenInclusion w) x)
  let S := ℓ.ker.map J.toLinearMap
  let G : Ix4→ChartBilinear :=
    ![chartB Fr z,chartB (writtenFixedHodge g Fr hand) z,chartB Kr z,
      chartB (writtenFixedHodge g Kr hand) z]
  have original : (A.chart p).symm x=p := (A.chart p).left_inv (A.memSource p)
  obtain ⟨live,read⟩ := geom x xw
  rw [original] at live read
  have val : actualSpinDoubleSignedProfile (Cut.t j p)=0 := (Cut.read j p live).symm.trans sz
  let profile := actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign
  have small : |Cut.t j p|≤2 := profile.2.2.2.2.2 _ (by rw [val,abs_zero]; norm_num)
  have xc : x 0=0 := by
    have q : d*x 0=0 := read.symm.trans ((profile.2.1 _ small).symm.trans val)
    exact (mul_eq_zero.mp q).resolve_left dp.ne'
  obtain ⟨_,screen,mixed⟩ := the_cutoff_of_the_very_same_actual_odd_finite_graph_produces_its_own_angular_screen_and_every_original_mixed_zero_row
    Cut j (A.chart p) x xc d dp W₀ wo xw geom w par dw Q axes g Fr Kr z hand unit split sp four
  have tS : T∈S := (screen T).mpr ⟨t0,t1⟩
  obtain ⟨v₀,kv,Jv⟩ := tS
  have each (i : Ix4) (n v : SpaceTimeModel) (orth : ∀u∈S,chartB g z n u=0) (tang : v∈S) : G i n v=0 := by
    obtain ⟨a,b,c,d⟩ := mixed n v orth tang
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  exact ⟨tz,Tz,chartB g z,T,D,lam,κ,J,v₀,G,c,Dp,den,sym,Jv.symm,kv,gram,pos,bc,form,each⟩

#print axioms the_actual_odd_finite_seam_uses_its_own_cutoff_and_unchanged_four_physical_fields_to_supply_the_native_weak_inward_seed
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
