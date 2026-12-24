import integration_tod3.SpinActualMarkedEnergyVector
import integration_tod3.SpinActualSpatialCollarFaceOverlap
import integration_tod3.PairedFluxPhysicalSides

/-! The physical E_+ and the actual scalar gradient make one
continuous, chart-independent transport residual on the original
spatial half. Its h-square is exactly the paired-flux residual in
any native Cholesky frame, not a second independent scalar control. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 RestHarmonic PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def actualSpatialNativeGradient (A : ActualSpatialMetricAtlas M) (v : M→ℝ)
    (p : M) (y : SpaceModel) : SpaceModel :=
  restMassActualAtlasLapseCurrent A (fun x=>v x+1) p y-restMassActualAtlasLapseCurrent A v p y

theorem actual_spatial_native_gradient_smooth (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (p : M) :
    ContDiffOn ℝ ∞ (actualSpatialNativeGradient A v p) (A.chart p).target :=
  (rest_mass_actual_atlas_lapse_current_smooth A _ (fun a=>(vs a).add contDiffOn_const) p).sub
    (rest_mass_actual_atlas_lapse_current_smooth A v vs p)

theorem actual_spatial_native_gradient_recharts (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (p q x : M)
    (hx : x∈(A.chart p).source∩(A.chart q).source) :
    fderiv ℝ (A.transition p q) (A.chart p x) (actualSpatialNativeGradient A v p (A.chart p x))=
      actualSpatialNativeGradient A v q (A.chart q x) := by
  unfold actualSpatialNativeGradient
  rw [map_sub,rest_mass_actual_atlas_lapse_current_same_physical_vector A _ (fun a=>(vs a).add contDiffOn_const)
    p q x hx,rest_mass_actual_atlas_lapse_current_same_physical_vector A v vs p q x hx]

theorem actual_spatial_native_gradient_is_inverse_raised (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (p : M) (y : SpaceModel)
    (hy : y∈(A.chart p).target) :
    (actualSpatialNativeGradient A v p y).ofLp=(A.metric p y)⁻¹.mulVec
      (normCutSpatialPartial (v ∘ (A.chart p).symm) y) := by
  let q := v ∘ (A.chart p).symm
  have D : DifferentiableAt ℝ q y := (((vs p y hy).contDiffAt
    ((A.chart p).open_target.mem_nhds hy))).differentiableAt (by simp)
  have Q : normCutSpatialPartial (fun z=>q z+1) y=normCutSpatialPartial q y := by
    funext j
    have K : HasFDerivAt (fun z=>q z+1) (fderiv ℝ q y) y := D.hasFDerivAt.add_const 1
    rw [normCutSpatialPartial,normCutSpatialPartial,K.fderiv]
  funext i
  change (q y+1)*(restMassNativeGradient (A.metric p) (fun z=>q z+1) y i)-
    q y*(restMassNativeGradient (A.metric p) q y i)=(A.metric p y)⁻¹.mulVec (normCutSpatialPartial q y) i
  unfold restMassNativeGradient
  rw [Q]
  let K : ℝ := ∑ j : Ix3,(A.metric p y)⁻¹ i j*normCutSpatialPartial q y j
  change (q y+1)*K-q y*K=K
  ring

theorem actual_spin_coframe_times_inverse_metric (h : SpinRealMatrix)
    (sy : ∀ i j,h i j=h j i)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    actualSpinCoframe h*h⁻¹=(actualSpinFrame h).transpose := by
  obtain ⟨H,d⟩ := actual_spin_coframe_gram_positive h sy po
  have P : (actualSpinFrame h).transpose*h=actualSpinCoframe h := by
    calc
      _=(actualSpinFrame h).transpose*((actualSpinCoframe h).transpose*actualSpinCoframe h) :=
        congrArg (fun k : SpinRealMatrix=>(actualSpinFrame h).transpose*k) H.symm
      _=_ := by
        rw [←Matrix.mul_assoc,←Matrix.transpose_mul,(actual_spin_coframe_dual_exact h sy po).1,
          Matrix.transpose_one,Matrix.one_mul]
  have W : IsUnit h.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [←H,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero d.ne' d.ne'
  rw [←P,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ W,Matrix.mul_one]

def actualPhysicalTransportEPlusVector (E Z : RestActualSpatialDivergenceField A)
    (p : M) (y : SpaceModel) : SpaceModel :=
  E.vector p y-(1/2:ℝ) • Z.vector p y

def actualPhysicalTransportNativeEPlus (E Z : RestActualSpatialDivergenceField A)
    (p : M) (y : SpaceModel) : Tangent :=
  (actualSpinCoframe (A.metric p y)).mulVec (actualPhysicalTransportEPlusVector E Z p y).ofLp

def actualPhysicalTransportVector (v : M→ℝ) (E Z : RestActualSpatialDivergenceField A)
    (p : M) (y : SpaceModel) : SpaceModel :=
  (2:ℝ) • actualSpatialNativeGradient A v p y-
    v ((A.chart p).symm y) • actualPhysicalTransportEPlusVector E Z p y

def actualPhysicalTransportSquare (v : M→ℝ) (E Z : RestActualSpatialDivergenceField A)
    (x : M) : ℝ :=
  spinPhysicalQuadratic (A.metric x (A.chart x x)) (actualPhysicalTransportVector v E Z x (A.chart x x)).ofLp

theorem actual_physicalTransportVector_recharts (v : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (E Z : RestActualSpatialDivergenceField A) (p q x : M)
    (hx : x∈(A.chart p).source∩(A.chart q).source) :
    fderiv ℝ (A.transition p q) (A.chart p x) (actualPhysicalTransportVector v E Z p (A.chart p x))=
      actualPhysicalTransportVector v E Z q (A.chart q x) := by
  unfold actualPhysicalTransportVector actualPhysicalTransportEPlusVector
  rw [map_sub,map_smul,actual_spatial_native_gradient_recharts v vs _ _ _ hx,
    map_smul,map_sub,map_smul,E.changes p q x hx,Z.changes p q x hx,
    (A.chart p).left_inv hx.1,(A.chart q).left_inv hx.2]

theorem actual_physicalTransportSquare_reads_any_chart (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (E Z : RestActualSpatialDivergenceField A)
    (p x : M) (px : x∈(A.chart p).source) :
    actualPhysicalTransportSquare v E Z x=
      spinPhysicalQuadratic (A.metric p (A.chart p x)) (actualPhysicalTransportVector v E Z p (A.chart p x)).ofLp := by
  let y := A.chart x x
  let J := actualSpatialJacobian (A.transition x p) y
  have H := A.metricTransition x p x ⟨A.memSource x,px⟩
  change A.metric x y=J.transpose*A.metric p (A.transition x p y)*J at H
  rw [A.transition_reads (A.memSource x)] at H
  unfold actualPhysicalTransportSquare
  change spinPhysicalQuadratic (A.metric x y) (actualPhysicalTransportVector v E Z x y).ofLp=_
  rw [H,actual_spatial_metric_pull_quadratic]
  have Q := actual_physicalTransportVector_recharts v vs E Z x p x ⟨A.memSource x,px⟩
  have Q' : J.mulVec (actualPhysicalTransportVector v E Z x y).ofLp=
      (actualPhysicalTransportVector v E Z p (A.chart p x)).ofLp :=
    (actual_spatial_transfer_vector (fderiv ℝ (A.transition x p) y)
      (actualPhysicalTransportVector v E Z x y)).trans (congrArg WithLp.ofLp Q)
  rw [Q']

theorem actual_physicalTransportSquare_from_native_frame (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (E Z : RestActualSpatialDivergenceField A)
    (p x : M) (px : x∈(A.chart p).source)
    (sy : ∀ i j,A.metric p (A.chart p x) i j=A.metric p (A.chart p x) j i)
    (po : ∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p x)) V) :
    let y := A.chart p x
    actualPhysicalTransportSquare v E Z x=
      sq3 ((2:ℝ) • actualNativeFrameD (A.metric p) (v ∘ (A.chart p).symm) y-
        v x • actualPhysicalTransportNativeEPlus E Z p y) := by
  intro y
  let h := A.metric p y
  let C := actualSpinCoframe h
  have F := (actual_spin_coframe_gram_positive h sy po).1
  have G := actual_spin_coframe_times_inverse_metric h sy po
  rw [actual_physicalTransportSquare_reads_any_chart v vs E Z p x px]
  change spinPhysicalQuadratic h (actualPhysicalTransportVector v E Z p y).ofLp=_
  rw [← F,show C.transpose*C=C.transpose*1*C by rw [Matrix.mul_one],actual_spatial_metric_pull_quadratic]
  have Q : ∀ w : Tangent,spinPhysicalQuadratic (1:SpinRealMatrix) w=sq3 w := by
    intro w
    simp [spinPhysicalQuadratic,sq3,dot3,Fin.sum_univ_three,Matrix.one_apply,ite_mul]
  rw [Q]
  congr 1
  rw [show (actualPhysicalTransportVector v E Z p y).ofLp=
      (2:ℝ) • (actualSpatialNativeGradient A v p y).ofLp-
      v x • (actualPhysicalTransportEPlusVector E Z p y).ofLp from by
    unfold actualPhysicalTransportVector
    rw [(show (A.chart p).symm y=x from (A.chart p).left_inv px)]
    rfl]
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
    actual_spatial_native_gradient_is_inverse_raised v vs p y ((A.chart p).map_source px),
    Matrix.mulVec_mulVec,G]
  rfl

theorem actual_physicalTransportVector_smooth (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (E Z : RestActualSpatialDivergenceField A) (p : M) :
    ContDiffOn ℝ ∞ (actualPhysicalTransportVector v E Z p) (A.chart p).target :=
  ((actual_spatial_native_gradient_smooth v vs p).const_smul 2).sub
    ((vs p).smul ((E.smooth p).sub ((Z.smooth p).const_smul (1/2:ℝ))))

theorem actual_physicalTransportSquare_continuous (v : M→ℝ)
    (vs : restActualSpatialWrittenSmooth A v) (E Z : RestActualSpatialDivergenceField A) :
    Continuous (actualPhysicalTransportSquare v E Z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := A.chart x
  let V := actualPhysicalTransportVector v E Z x
  let r := fun y=>spinPhysicalQuadratic (A.metric x y) (V y).ofLp
  have xc := A.memSource x
  have ys := e.map_source xc
  have vc := (actual_physicalTransportVector_smooth v vs E Z x).continuousOn
  have c (i : Ix3) : ContinuousOn (fun y=>V y i) e.target :=
    (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) i).comp_continuousOn vc
  have rc : ContinuousOn r e.target := by
    unfold r spinPhysicalQuadratic
    exact continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>
      (((A.metricSmooth x i j).continuousOn.mul (c i))).mul (c j)))
  have C := (rc.continuousAt (e.open_target.mem_nhds ys)).comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds xc))
  have eq : actualPhysicalTransportSquare v E Z=ᶠ[𝓝 x](r ∘ e) :=
    (e.open_source.eventually_mem xc).mono
      (fun z hz=>actual_physicalTransportSquare_reads_any_chart v vs E Z x z hz)
  exact C.congr eq.symm

theorem actual_physicalTransportNativeEPlus_continuous_on (E Z : RestActualSpatialDivergenceField A)
    (p : M) (i : Ix3)
    (sym : ∀ y∈(A.chart p).target,∀ j k,A.metric p y j k=A.metric p y k j)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V) :
    ContinuousOn (fun y=>actualPhysicalTransportNativeEPlus E Z p y i) (A.chart p).target := by
  have C := (actual_native_spin_frames_smooth (A.chart p).target (A.metric p) (A.metricSmooth p) sym po).1
  have VC : ContinuousOn (actualPhysicalTransportEPlusVector E Z p) (A.chart p).target :=
    ((E.smooth p).sub ((Z.smooth p).const_smul (1/2:ℝ))).continuousOn
  have M (j : Ix3) : ContinuousOn (fun y=>actualPhysicalTransportEPlusVector E Z p y j)
      (A.chart p).target := (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) j).comp_continuousOn VC
  unfold actualPhysicalTransportNativeEPlus Matrix.mulVec dotProduct
  exact continuousOn_finsetSum _ (fun j _=>(C i j).continuousOn.mul (M j))

theorem actual_physicalTransportNativeEPlus_reads_same_book_slot
    (E Z : RestActualSpatialDivergenceField A) (p : M) (y : SpaceModel)
    (S : ActualPairSlot) (b : ℝ) (e X : V3)
    (sy : ∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (er : (E.vector p y).ofLp=(actualSpinFrame (A.metric p y)).mulVec (EStar S e b))
    (zr : (Z.vector p y).ofLp=(actualSpinFrame (A.metric p y)).mulVec (cross3 X S.c)) :
    actualPhysicalTransportNativeEPlus E Z p y=EPlus S e X b := by
  unfold actualPhysicalTransportNativeEPlus actualPhysicalTransportEPlusVector EPlus
  change (actualSpinCoframe (A.metric p y)).mulVec ((E.vector p y).ofLp-
    (1/2:ℝ) • (Z.vector p y).ofLp)=_
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,er,zr,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    (actual_spin_coframe_dual_exact _ sy po).1,Matrix.one_mulVec,Matrix.one_mulVec]

#print axioms actual_spatial_native_gradient_is_inverse_raised
#print axioms actual_spin_coframe_times_inverse_metric
#print axioms actual_physicalTransportSquare_reads_any_chart
#print axioms actual_physicalTransportSquare_from_native_frame
#print axioms actual_physicalTransportSquare_continuous
#print axioms actual_physicalTransportNativeEPlus_continuous_on
#print axioms actual_physicalTransportNativeEPlus_reads_same_book_slot
end
end EMClassification.Tod3.SpinClifford