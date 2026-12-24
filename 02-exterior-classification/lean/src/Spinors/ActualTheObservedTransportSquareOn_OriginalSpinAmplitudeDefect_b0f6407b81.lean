import integration_tod3.SpinActualAnInvolutivePhysicalIsometryTransportsOnlyTheOriginalSpatialObserverWithNoChoiceOfChart
import integration_tod3.SpinActualReflectionTransportSquare
import integration_tod3.SpinActualWrittenScalarSmoothnessFollowsTheSamePhysicalReflectionAndGenuineRestriction
import integration_tod3.PairedFluxActualOriginalSwitchBorel

/-! Define the residual on the chosen open observing half by pulling the
same real spin amplitude back to the physical original half. The density
used by Dirac is the genuine squared transport defect in any observed
native chart there. Only the auxiliary scalar is zero outside that half. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12100000

theorem actual_native_transport_square_is_invariant_when_its_original_covector_is_sent_by_the_same_isometry
    (h g : SpatialCov2) (T : SpaceModel→SpaceModel) (x : SpaceModel) (f : SpaceModel→ℝ)
    (tD : DifferentiableAt ℝ T x) (fD : DifferentiableAt ℝ f (T x))
    (sy : ∀ i j,h x i j=h x j i) (sy' : ∀ i j,g (T x) i j=g (T x) j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (pos' : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g (T x)) v)
    (metric : h x=actualNativeSpatialMetricPull g T x) (E : Tangent) :
    let W := actualNativeReflectedFrameMap h g T x
    sq3 ((2:ℝ) • actualNativeFrameD h (f ∘ T) x-f (T x) • E)=
      sq3 ((2:ℝ) • actualNativeFrameD g f (T x)-f (T x) • W.mulVec E) := by
  intro W
  obtain ⟨ort,_,read⟩ := actual_native_reflection_gradient_and_same_transport_pair
    h g T f x tD fD sy sy' pos pos' metric
  have det : IsUnit W.det := by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    have d := congrArg Matrix.det ort
    change (W*W.transpose).det=(1:SpinRealMatrix).det at d
    rw [Matrix.det_mul,Matrix.det_transpose,bad,Matrix.det_one,zero_mul] at d
    norm_num at d
  have asInv : W.transpose=W⁻¹ := by
    have r := congrArg (fun X : SpinRealMatrix=>W⁻¹*X) ort
    change W⁻¹*(W*W.transpose)=W⁻¹*1 at r
    rwa [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ det,Matrix.one_mul,Matrix.mul_one] at r
  have id : W.transpose.mulVec (W.mulVec E)=E := by
    rw [asInv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ det,Matrix.one_mulVec]
  have eq := read (W.mulVec E)
  change sq3 ((2:ℝ) • actualNativeFrameD h (f ∘ T) x-f (T x) • W.transpose.mulVec (W.mulVec E))=_
    at eq
  rwa [id] at eq

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
theorem actual_same_original_transport_square_on_the_chosen_open_half_reads_the_native_observed_spin_amplitude
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (sy : ∀ p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (f : M→ℝ) (fs : restActualSpatialWrittenSmooth A f) :
    let w := fun x : U=>f (ρ x.val)
    let r := actualOriginalHalfScalarZeroExtension (ρ ⁻¹' U)
      (fun x=>actualPhysicalTransportSquare w E Z ⟨ρ x.val,x.property⟩)
    Measurable r ∧ ∀ p y,y∈A.halfWrittenTarget (ρ ⁻¹' U) p→
      r ((A.chart p).symm y)=
      sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (f ∘ (A.chart p).symm) y-
        f ((A.chart p).symm y) • actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z p y) := by
  classical
  intro w r
  let C := A.restrictOpen U Uo
  have ws : restActualSpatialWrittenSmooth C w :=
    ActualSpatialMetricAtlas.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas (A:=A) U Uo
      (f ∘ ρ) (H.actual_same_scalar_written_smoothness_after_the_genuine_isometry f fs)
  have cc : Continuous (actualPhysicalTransportSquare w E Z) :=
    actual_physicalTransportSquare_continuous w ws E Z
  have pull : Continuous (fun x : (ρ ⁻¹' U)=> (⟨ρ x.val,x.property⟩ : U)) :=
    (ρ.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨actual_original_half_scalar_zero_extension_measurable _ ((Uo.preimage ρ.continuous).measurableSet)
    _ (cc.comp pull).measurable,?_⟩
  intro p y yt
  let x := (A.chart p).symm y
  let X : U := ⟨ρ x,yt.2⟩
  let q := X.val
  let z := A.chart q q
  let T := A.chart p ∘ ρ ∘ (A.chart q).symm
  let g := A.metric p
  let h := A.metric q
  let e := f ∘ (A.chart p).symm
  let V := actualPhysicalTransportEPlusVector E Z X z
  let W := actualNativeReflectedFrameMap h g T z
  let E₀ := (actualSpinCoframe (h z)).mulVec V.ofLp
  have xq : q∈(A.chart q).source := A.memSource q
  have xp : ρ q∈(A.chart p).source := by
    change ρ (ρ x)∈(A.chart p).source
    rw [inv]
    exact (A.chart p).map_target yt.1
  have zr : C.chart X X=z := A.restrictOpenChart_apply U Uo X X
  have zt : z∈(A.chart q).target := (A.chart q).map_source xq
  have zc : z∈(C.chart X).target := zr ▸ (C.chart X).map_source (C.memSource X)
  have TY : T z=y := by
    change A.chart p (ρ ((A.chart q).symm (A.chart q q)))=y
    rw [(A.chart q).left_inv xq]
    change A.chart p (ρ (ρ x))=y
    rw [inv]
    exact (A.chart p).right_inv yt.1
  have hR : r x=actualPhysicalTransportSquare w E Z X := by
    have hx : x∈ρ ⁻¹' U := yt.2
    change actualOriginalHalfScalarZeroExtension (ρ ⁻¹' U)
      (fun v=>actualPhysicalTransportSquare w E Z ⟨ρ v.val,v.property⟩) x=_
    rw [actualOriginalHalfScalarZeroExtension,dite_eq_left hx]
  have syc : ∀ a b,h z a b=h z b a := sy q z zt
  have poc : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h z) v := pos q z zt
  have native := actual_physicalTransportSquare_from_native_frame w ws E Z X X
    (C.memSource X) (by rw [zr];exact syc) (by rw [zr];exact poc)
  change actualPhysicalTransportSquare w E Z X=
    sq3 ((2:ℝ) • actualNativeFrameD h (w ∘ (C.chart X).symm) (C.chart X X)-
      w X • actualPhysicalTransportNativeEPlus E Z X (C.chart X X)) at native
  have val : w X=f x := by
    change f (ρ (ρ x))=f x
    rw [inv]
  have near : w ∘ (C.chart X).symm=ᶠ[𝓝 z]e ∘ T := by
    have nz : z∈A.isometryWrittenOverlap ρ q p := by
      refine ⟨zt,?_⟩
      change ρ ((A.chart q).symm (A.chart q q))∈(A.chart p).source
      rwa [(A.chart q).left_inv xq]
    filter_upwards [(C.chart X).open_target.eventually_mem zc,
      (A.isometryWrittenOverlap_open ρ q p).eventually_mem nz] with a ha hp
    have eq : (((C.chart X).symm a).val)=(A.chart q).symm a :=
      A.restrictOpenChart_inv_apply U Uo X a ha
    change f (ρ (((C.chart X).symm a).val))=f ((A.chart p).symm (A.chart p (ρ ((A.chart q).symm a))))
    rw [eq]
    have pp : ρ ((A.chart q).symm a)∈(A.chart p).source := hp.2
    exact (congrArg f ((A.chart p).left_inv pp)).symm
  have gd : actualNativeFrameD h (w ∘ (C.chart X).symm) z=actualNativeFrameD h (e ∘ T) z := by
    unfold actualNativeFrameD normCutSpatialPartial
    rw [near.fderiv_eq]
  have Et : actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z p y=W.mulVec E₀ := by
    have v := actual_native_EPlus_in_the_chosen_half_uses_the_forward_image_of_the_single_original_vector
      A ρ H inv U Uo E Z p X y yt.1 yt.2 xq
    change actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z p y=
      (actualSpinCoframe (g y)).mulVec (fderiv ℝ T z (actualPhysicalTransportEPlusVector E Z X (C.chart X X))).ofLp at v
    rw [zr] at v
    rw [v,←TY]
    let L := actualSpatialTransferMatrix (fderiv ℝ T z)
    have trueV : (fderiv ℝ T z V).ofLp=L.mulVec V.ofLp :=
      (actual_spatial_transfer_vector (fderiv ℝ T z) V).symm
    have I := (actual_spin_coframe_dual_exact (h z) syc poc).2
    change (actualSpinCoframe (g (T z))).mulVec (fderiv ℝ T z V).ofLp=
      (actualSpinCoframe (g (T z))*L*actualSpinFrame (h z)).mulVec
        ((actualSpinCoframe (h z)).mulVec V.ofLp)
    rw [trueV,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc _ (actualSpinFrame (h z)),I,Matrix.mul_one]
  have yd : DifferentiableAt ℝ e (T z) := by
    rw [TY]
    exact ((fs p y yt.1).contDiffAt ((A.chart p).open_target.mem_nhds yt.1)).differentiableAt (by simp)
  have Mr : h z=actualNativeSpatialMetricPull g T z := H.chartMetric q p q xq xp
  have Td : DifferentiableAt ℝ T z := H.actual_written_regular q p q xq xp
  have TYt : T z∈(A.chart p).target := TY.symm ▸ yt.1
  have eV : e (T z)=f x := congrArg e TY
  have sq := actual_native_transport_square_is_invariant_when_its_original_covector_is_sent_by_the_same_isometry
    h g T z e Td yd syc (sy p _ TYt) poc (pos p _ TYt) Mr E₀
  change sq3 ((2:ℝ) • actualNativeFrameD h (e ∘ T) z-e (T z) • E₀)=
    sq3 ((2:ℝ) • actualNativeFrameD g e (T z)-e (T z) • W.mulVec E₀) at sq
  rw [eV,←Et,TY] at sq
  rw [hR,native,zr,gd,val]
  exact sq

#print axioms actual_native_transport_square_is_invariant_when_its_original_covector_is_sent_by_the_same_isometry
#print axioms actual_same_original_transport_square_on_the_chosen_open_half_reads_the_native_observed_spin_amplitude
end
end EMClassification.Tod3.SpinClifford
