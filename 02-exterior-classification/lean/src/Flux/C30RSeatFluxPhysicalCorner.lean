import _native_ldh_flux_15.C30RSeatFluxCompatFourForms
import _native_ldh_flux_15.C30RSeatFluxEnds
import TOD2_FORWARD_KN_ACTUAL_ONE_REAL_HORIZON_EDGE_LABEL_GIVES_ITS_OWN_NONVANISHING_ERNST_THE_TRUE_PHASED_COULOMB_POTENTIAL_BOTH_REGISTERED_MAXWELL__H584528B0E1_M111

/-! §7 at an actual registered bifurcation face.
The phased physical Faraday/Hodge and the corrected Komar pair come from the supplied label, not
from four zero-trace hypotheses; X and Z are raised with the actual
induced Gram. The remaining geometric registration is the equality of
the section's screen with the lip and positivity of the induced metric.
No lapse, conormal flux, or candidate raised field is input. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

local notation "E" => SpaceTimeModel

def CanonicalConormalSectionLaw (H:ClassificationInput (M:=M) (S:=S)) (p:M)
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
    0<q ∧ ℓ X=0 ∧ ℓ Z=0 ∧
      ∀(n:SpaceTimeModel)(pval:ℝ),(∀w:SpaceModel,R n (J w)=0) →
        (-R n T)=0 ∧
        (∀(Evec:SpaceModel)(u:ℝ),ℓ ((2*max (u^2-u^2)
          (((4:ℝ)/5*((-R n T)/(pval+2)))*(u^2+u^2))) • Evec-(u^2+u^2) • Z)=0)

theorem canonical_raised_trace_of_a_horizontal_face
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (D:H.OriginalOneSideCornerJetBox p)
    (α:ℝ) (U Φ:ℂ) (F:Ix4→Cov2) :
    let z:=extChartAt STModel p p
    let Y:=OriginalCornerTransversePlane D.axis
    let lip:=fun y:Y=>z+D.frame (D.timeActualLip y,D.spatialActualLip y)
    writtenGenerator H.flow p z∈(fderiv ℝ lip 0).range →
    (∀y:Y,y≠0→0<chartB (coordTensor H.g p) z (fderiv ℝ lip 0 y) (fderiv ℝ lip 0 y)) →
    (∀(i:Ix4)(h:SpaceModel→ℝ),h∈({D.upperSpatialContinuation,D.lowerSpatialContinuation}:Set (SpaceModel→ℝ))→∀a:Y,
      chartB (F i) z (D.nativeCornerSheetNullAxis h 0) (fderiv ℝ lip 0 a)=0) →
    CanonicalConormalSectionLaw H p D α U Φ F := by
  intro z Y lip tg sp mixOne J ℓ δ κ δpos _ _ _ S₀ B T q R L c X Ω Z screen positive
  have Tmem:T∈S₀:=S₀.smul_mem α tg
  have qpos:0<q:=by
    obtain ⟨y,hy⟩:=Tmem
    have nonnegative:0≤B T T := by
      rw [←hy]
      by_cases ey:y=0
      · simp [ey]
      · exact (sp y ey).le
    dsimp only [q]
    linarith
  have symmetric (a b:SpaceTimeModel):B a b=B b a:=by
    change chartB (coordTensor H.g p) z a b=chartB (coordTensor H.g p) z b a
    rw [chartB_physical,chartB_physical]
    exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
  have rs:∀ a b,R a b=R b a:=actual_native_the_same_finite_face_rank_metric_is_symmetric B T δ 1 symmetric
  have pd (u:Tangent) (ne:u≠0):
      0<spinPhysicalQuadratic (actualNativeFiniteFaceGram R (fun i=>J (endUnitAxis i))) u := by
    let v:SpaceModel:=WithLp.toLp 2 u
    have hv:v≠0:=fun h=>ne (congrArg (fun w:SpaceModel=>w.ofLp) h)
    exact (positive v hv).trans_eq (actual_native_the_true_finite_face_written_Gram_reads_the_same_actual_quadratic_on_every_section_tangent R J v)
  have xr:∀ w:SpaceModel,R (J X) (J w)=κ*R T (J w):=by
    intro w
    exact actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents
      R J (κ • (R T).comp J) rs pd w
  have Zr (w:SpaceModel):R (J Z) (J w)=actualSpinOriginalFiniteFaceProjectiveCurvatureRead F z (L (J w)) (L (J X)) U Φ q:=by
    calc
      _=Ω w:=actual_native_the_true_horizontal_Gram_raises_the_single_original_face_height_on_all_real_spatial_tangents R J Ω rs pd w
      _=∑ i:Ix4,c i*chartB (F i) z (L (J w)) (L (J X)):=by
        simp only [Ω,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,smul_eq_mul] <;> rfl
      _=_:=(actual_spin_the_true_original_face_projective_curvature_value_is_exactly_the_four_native_physical_form_combination F z (L (J w)) (L (J X)) U Φ q).symm
  have Z0:ℓ Z=0 := actual_spin_the_same_registered_projective_curvature_has_zero_genuine_conormal_flux_on_the_original_compact_face
    H p D J ℓ X Z α δ κ δpos F U Φ tg screen
    (fun i a=>⟨mixOne i _ (by simp) a,mixOne i _ (by simp) a⟩) qpos.ne' symmetric positive xr Zr
  have Xt:T∈ℓ.ker.map J.toLinearMap:=by rw [screen];exact Tmem
  obtain ⟨v,vm,eq⟩:=Xt
  change J v=T at eq
  have vx:ℓ v=0:=vm
  have eqX:X=κ • v:= by
    by_contra dif
    have nz:=sub_ne_zero.mpr dif
    have px:=positive _ nz
    have test:=xr (X-κ • v)
    let d:=X-κ • v
    have first:J d=J X-κ • J v := by simp only [d,map_sub,map_smul]
    have value:R (J d) (J d)=0:=by
      calc
        _=(R (J X)-κ • R (J v)) (J d):=by
          exact congrArg (fun row:SpaceTimeModel→L[ℝ]ℝ=>row (J d))
            ((congrArg R first).trans (by simp only [map_sub,map_smul]))
        _=R (J X) (J d)-κ*R (J v) (J d):=rfl
        _=0:=by rw [eq,xr,sub_self]
    linarith only [value,px]
  refine ⟨qpos,by rw [eqX,map_smul,vx,smul_zero],Z0,?_⟩
  intro n pval perpendicular
  have nt:R n T=0:=by rw [←eq];exact perpendicular v
  refine ⟨by simp [nt],?_⟩
  intro Evec u
  simp [Z0,nt]

/-- No free end potentials, rotated form, or hypothesized curvature trace:
the same labelled original open room supplies them before choosing J. -/
theorem original_registered_face_owns_the_switched_zero_trace_for_every_genuine_horizontal_section
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (hP:l.point∈H.HplusClosed) (hM:l.point∈H.HminusClosed) (θ:ℝ):
    let p:=l.point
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
    ∃(D:H.OriginalOneSideCornerJetBox p) (side:Set M) (W:Set E) (U Φ:E→ℂ) (F B L Li:Cov2),
      IsOpen side ∧ p∈closure side ∧ side⊆H.outside ∧ l.germ=𝓝[side] p ∧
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
      CanonicalConormalSectionLaw H p D α (U z) (Φ z) ![F,B,L,Li] := by
  intro p χ z α ap H' reg o' ar br Fθ Dθ KR KI
  obtain ⟨D,side,W,U,Φ,F,B,L,Li,os,pc,sub,germ,tag,ow,pw,tar,price,us,ps,sm,raw,Tg,sp,zero⟩:=
    H.kn_actual_one_original_edge_label_has_one_common_smooth_boundary_room_with_its_nondegenerate_true_Ernst_phased_charge_actual_marked_Hodge_and_Komar_forms_and_their_two_axis_mixed_zeros A l hP hM θ
  refine ⟨D,side,W,U,Φ,F,B,L,Li,os,pc,sub,germ,tag,ow,pw,tar,price,us,ps,sm,raw,?_⟩
  apply canonical_raised_trace_of_a_horizontal_face H p D α (U z) (Φ z) ![F,B,L,Li] Tg sp
  intro i h hh a
  have row:=zero h hh a
  fin_cases i
  · exact row.1
  · exact row.2.1
  · exact row.2.2.1
  · exact row.2.2.2

#print axioms canonical_raised_trace_of_a_horizontal_face
#print axioms original_registered_face_owns_the_switched_zero_trace_for_every_genuine_horizontal_section
end
end EMClassification.Tod3.C30RSeatFlux
