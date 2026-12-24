import _native_ldh_flux_15.C30RSeatFluxTrueEdge
import _native_ldh_flux_15.C30RSeatFluxInwardArrays
import C30RSeatEndsCornerTrace
import integration_tod3.RestActualOriginalPhysicalEndReceipt

/-! R20 and the physical M111 room use one and the same end label and
one-sided filter. This theorem does not identify chosen jet boxes by
definition, or assert that single-sheet ends are bifurcate ends. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd PairedGeometry SwitchedFlux EMClassification.PairedFlux RestHarmonic Recovery ChartCovariance C30RSeatEnds
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 0
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => SpaceTimeModel

def OneSidedPhysicalScalarLaw (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (D:H.OriginalOneSideCornerJetBox p) (α:ℝ) (U Φ:ℂ) (F:Ix4→Cov2) : Prop :=
    ∀(J:SpaceModel→L[ℝ]SpaceTimeModel)(ℓ:SpaceModel→L[ℝ]ℝ)
      (δ κ:ℝ),0<δ →
    let Y:=OriginalCornerTransversePlane D.axis
    let z:=extChartAt STModel p p
    let lip:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let S₀:=(fderiv ℝ lip 0).range
    let B:=chartB (coordTensor H.g p) z
    let T:=α • writtenGenerator H.flow p z
    let q:=1+B T T
    let R:=actualNativeFiniteFaceRankMetric B T δ 1
    let L:=actualNativeFiniteFaceTangentialRank B T 1
    let c:=actualSpinOriginalFiniteFaceCurvatureFourRealCoefficients U Φ q
    let X:=actualNativeFiniteFaceRaisedHeight R J (κ • (R T).comp J)
    let Ω:SpaceModel→L[ℝ]ℝ := ∑ i:Ix4,c i • (((chartB (F i) z).flip (L (J X))).comp (L.comp J))
    let Z:=actualNativeFiniteFaceRaisedHeight R J Ω
    ℓ.ker.map J.toLinearMap=S₀ →
    (∀ w:SpaceModel,w≠0→0<R (J w) (J w)) →
    ∀(f:Filter SpaceModel)(S:SpaceModel→ActualPairSlot)
      (v w e:SpaceModel→ℝ)(u K:ℝ)(h:SpaceModel→SpinRealMatrix)(d c:SpaceModel→Tangent)
      (r:SpaceModel→ChartBilinear)(n T₁:SpaceModel→E)(n₀:E),
      (∀x:SpaceModel,R n₀ (J x)=0) →
      Tendsto r f (𝓝 R) → Tendsto n f (𝓝 n₀) → Tendsto T₁ f (𝓝 T) →
      (∀ᶠy in f,(S y).n= -(r y (n y) (T₁ y))) →
      Tendsto v f (𝓝 u) → Tendsto w f (𝓝 u) → (∀ᶠy in f,|e y|≤K) →
      Tendsto h f (𝓝 (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i)))) →
      Tendsto d f (𝓝 (fun i=>ℓ (endUnitAxis i))) → Tendsto c f (𝓝 (fun i=>Ω (endUnitAxis i))) →
      Tendsto (fun y=>2*max ((v y)^2-(w y)^2) ((S y).t*((v y)^2+(w y)^2))*e y-
         ((v y)^2+(w y)^2)*finiteRaisedConormal (h y) (d y) (c y)) f (𝓝 0)

theorem one_sided_scalar_from_same_canonical_conormal
    (H:ClassificationInput (M:=M) (S:=S)) (p:M)
    (D:H.OriginalOneSideCornerJetBox p) (α:ℝ)(U Φ:ℂ)(F:Ix4→Cov2)
    (real:CanonicalConormalSectionLaw H p D α U Φ F):OneSidedPhysicalScalarLaw H p D α U Φ F := by
  intro J ℓ δ κ δpos Y z lip S₀ B T q R L c₀ X Ω Z screen positive f S' v w e u K h d c r n T₁ n₀ perp rL nL tL lapse vl wl eb hl dl cl
  obtain ⟨_,_,zero,zt⟩:=real J ℓ δ κ δpos screen positive
  have sym (a b:E):B a b=B b a:=by
    change chartB (coordTensor H.g p) z a b=chartB (coordTensor H.g p) z b a
    rw [chartB_physical,chartB_physical]
    exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
  have rs:∀a b,R a b=R b a:=actual_native_the_same_finite_face_rank_metric_is_symmetric B T δ 1 sym
  have nz:-(R n₀ T)=0:=(zt n₀ 0 perp).1
  have nl:Tendsto (fun y=>(S' y).n) f (𝓝 0):=by
    have a:ContinuousAt (fun v:ChartBilinear×E=>v.1 v.2) (R,n₀):=continuousAt_fst.clm_apply continuousAt_snd
    have b:ContinuousAt (fun v:(E→L[ℝ]ℝ)×E=>v.1 v.2) (R n₀,T):=continuousAt_fst.clm_apply continuousAt_snd
    have rn:Tendsto (fun y=>r y (n y)) f (𝓝 (R n₀)):=a.tendsto.comp (rL.prodMk_nhds nL)
    have term:Tendsto (fun y=> -(r y (n y) (T₁ y))) f (𝓝 (-(R n₀ T))):=(b.tendsto.comp (rn.prodMk_nhds tL)).neg
    rw [nz] at term
    exact term.congr' (lapse.mono (fun y h=>h.symm))
  change ℓ (actualNativeFiniteFaceRaisedHeight R J Ω)=0 at zero
  exact one_sided_genuine_arrays_pay_the_scalar_flux S' v w e u K h d c R J ℓ Ω rs positive zero nl vl wl eb hl dl cl

theorem original_R20_double_end_label_simultaneously_owns_its_old_ADM_fields_its_zero_face_current_and_its_one_sided_scalar_flux_limit
    (H:ClassificationInput (M:=M) (S:=S)) (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet) (both:l.val.point∈H.HplusClosed∩H.HminusClosed) (τ θ:ℝ):
    ∃ A:RestActualOriginalPhysicalEndReceipt H τ,
    let p:=l.val.point
    let χ:=extChartAt STModel p
    let z:=χ p
    let α:=A.a⁻¹
    let ap:=inv_pos.mpr A.a0
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
    let o':=knActualOrientationOnIdenticalOriginalRegion reg A.orientation
    let ar:=fun q=>α*A.electric q
    let br:=fun q=>α*A.magnetic q
    let Fθ:=actualRecoveryUnrotateTensor H.F (actualOrientedDual A.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let Dθ:=actualOrientedDual A.orientation H.g Fθ
    let KR:=knActualPhysicalCorrectedRealTwo H' o' ar br
    let KI:=actualCorrectedTwistTwo H' o' ar br
    ∃mark:H.ActualDoubleAxisMark l.val, mark.room.samePhysicalRegularMaximalSectionMarkedFaceRead mark.side ∧
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (U Φ:E→ℂ) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ 𝓝[mark.side] p=𝓝[side] p ∧ l.val.germ=𝓝[side] p ∧
      (∀ᶠ q in 𝓝 p,q∈side ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel)<(D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) ∧
      IsOpen W ∧ z∈W ∧ W⊆χ.target ∧
      (∀y∈W,1/4<(U y).re ∧ (1/2:ℝ)<1-(-(α^2*H.g (χ.symm y) (H.T (χ.symm y)) (H.T (χ.symm y))))) ∧
      ContDiffOn ℝ ∞ U W ∧ ContDiffOn ℝ ∞ Φ W ∧
      (∀i j,ContDiffOn ℝ ∞ (fun y=>F y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>B y i j) W ∧
        ContDiffOn ℝ ∞ (fun y=>L y i j) W ∧ ContDiffOn ℝ ∞ (fun y=>Li y i j) W) ∧
      (∀ᶠ q in 𝓝 p,q∈side → χ q∈W →
        U (χ q)=(1-knActualRawPhysicalMarkedErnst H A q)/2 ∧
        Φ (χ q)=Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H A q ∧
        F (χ q)=coordTensor Fθ p (χ q) ∧ B (χ q)=coordTensor Dθ p (χ q) ∧
        L (χ q)=coordTensor KR p (χ q) ∧
        Li (χ q)=coordTensor KI p (χ q)) ∧
      CanonicalConormalSectionLaw H p D α (U z) (Φ z) ![F,B,L,Li] ∧
      OneSidedPhysicalScalarLaw H p D α (U z) (Φ z) ![F,B,L,Li] := by
  obtain ⟨A,mark,read,D,side,W,U,Φ,F,B,L,Li,os,pc,sub,same,germ,tag,ow,pw,tar,price,us,ps,sm,raw,law⟩:=
    original_R20_finite_label_with_two_sheets_produces_the_ADM_source_the_real_corner_and_its_scalar_flux_on_the_same_one_sided_filter H R l both τ θ
  exact ⟨A,mark,read,D,side,W,U,Φ,F,B,L,Li,os,pc,sub,same,germ,tag,ow,pw,tar,price,us,ps,sm,raw,law,
    one_sided_scalar_from_same_canonical_conormal _ _ _ _ _ _ _ law⟩

#print axioms original_R20_double_end_label_simultaneously_owns_its_old_ADM_fields_its_zero_face_current_and_its_one_sided_scalar_flux_limit
end
end EMClassification.Tod3.C30RSeatFlux
