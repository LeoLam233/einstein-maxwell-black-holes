import integration_tod3.PairedFluxActualIntrinsicAtlas
import integration_tod3.RestActualSpatialGlobalCompactStokes
import integration_tod3.RestActualAtlasLapseCurrent
import integration_tod3.SpinActualFullSignedOverlapLift

/-! Make the physical divergence field from a genuinely smooth,
Jacobian-compatible vector. Its divergence is produced by the
actual written metric and Piola covariance, not specified as an
independent unknown. This is the shared compact Stokes interface. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def restActualWrittenVectorDivergence (A : ActualSpatialMetricAtlas M)
    (V : M→SpaceModel→SpaceModel) (p : M) (y : SpaceModel) : ℝ :=
  actualHorizontalIntrinsicDivergence (A.metric p) (fun z i=>V p z i) y

theorem rest_actual_native_vector_jacobian_push_is_pull
    (V : M→SpaceModel→SpaceModel)
    (changes : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x))
    {p q x : M} (hx : x∈(A.chart p).source∩(A.chart q).source) :
    (fun i=>V p (A.chart p x) i)=actualNativeSpatialVectorPull (A.transition p q)
      (fun z i=>V q z i) (A.chart p x) := by
  let y := A.chart p x
  let z := A.chart q x
  let f := A.transition p q
  let J := actualSpatialJacobian f y
  have fy : f y=z := A.transition_reads hx.1
  have pT := (A.chart p).map_source hx.1
  have H : A.metric p y=J.transpose*(A.metric q z)*J := by
    have W := A.metricTransition p q x hx
    change A.metric p y=J.transpose*(A.metric q (f y))*J at W
    rwa [fy] at W
  have J0 : IsUnit J.det := isUnit_iff_ne_zero.mpr (fun n=>by
    have D := congrArg Matrix.det H
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,n,zero_mul,zero_mul] at D
    exact (A.metricPositive p y pT).ne' D)
  have P : J.mulVec (fun i=>V p y i)=fun i=>V q z i := by
    rw [←changes p q x hx]
    exact actual_spatial_transfer_vector (fderiv ℝ f y) (V p y)
  change _=J⁻¹.mulVec (fun i=>V q (f y) i)
  rw [fy,←P,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ J0,Matrix.one_mulVec]

def restActualSpatialAxisRead (i : Ix3) : SpaceModel→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Ix3)).toContinuousLinearMap

def actual_ordinary_vector_as_switched
    (V : M→SpaceModel→SpaceModel)
    (vs : ∀ p,ContDiffOn ℝ ∞ (V p) (A.chart p).target)
    (changes : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x))
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y) :
    ActualWrittenSwitchedField A where
  left := fun _ _=>0
  right := fun _ _=>0
  E := fun _ _=>0
  J := fun p y i=>V p y i
  smoothLeft := fun _=>contDiffOn_const
  smoothRight := fun _=>contDiffOn_const
  smoothE := fun _ _=>contDiffOn_const
  smoothJ := fun p i=>((restActualSpatialAxisRead i).contDiff.comp_contDiffOn (vs p))
  symMetric := sym
  transitionSmooth := by
    intro p q x hx
    have H : A.chart p x∈(A.spinOverlap p q : Set SpaceModel) := by
      refine ⟨(A.chart p).map_source hx.1,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rw [(A.chart p).left_inv hx.1]
      exact hx.2
    exact (((smooth p q) _ H).contDiffAt ((A.spinOverlap p q).isOpen.mem_nhds H)).of_le (by simp)
  leftRead := fun _ _ _ _=>rfl
  rightRead := fun _ _ _ _=>rfl
  ERead := by intros; simp [actualNativeSpatialVectorPull]
  JRead := fun _ _ _ hx=>rest_actual_native_vector_jacobian_push_is_pull V changes hx

theorem rest_actual_ordinary_vector_divergence_recharts
    (V : M→SpaceModel→SpaceModel)
    (vs : ∀ p,ContDiffOn ℝ ∞ (V p) (A.chart p).target)
    (changes : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x))
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    {p q x : M} (hx : x∈(A.chart p).source∩(A.chart q).source) :
    restActualWrittenVectorDivergence A V p (A.chart p x)=
      restActualWrittenVectorDivergence A V q (A.chart q x) := by
  have E := (actual_ordinary_vector_as_switched V vs changes smooth sym).actual_same_intrinsic_scalar p q x hx
  change actualNativeSwitchIntrinsicDensity (A.metric p) (fun _=>0) (fun _=>0) (fun _=>0) (fun y i=>V p y i)
    (A.chart p x)=actualNativeSwitchIntrinsicDensity (A.metric q) (fun _=>0) (fun _=>0) (fun _=>0)
      (fun y i=>V q y i) (A.chart q x) at E
  simpa only [restActualWrittenVectorDivergence,actualNativeSwitchIntrinsicDensity,max_self,
    zero_mul,add_zero,zero_add,dot,Pi.zero_apply,mul_zero] using E

theorem rest_actual_written_vector_divergence_is_true_density
    (V : M→SpaceModel→SpaceModel)
    (vs : ∀ p,ContDiffOn ℝ ∞ (V p) (A.chart p).target)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) :
    (∑ i : Ix3,normCutSpatialPartial
      (fun z=>actualHorizontalChartDensity (A.metric p) z*V p z i) y i)=
      actualHorizontalChartDensity (A.metric p) y*restActualWrittenVectorDivergence A V p y := by
  let U := (A.chart p).target
  let h := A.metric p
  have O := (A.chart p).open_target
  have hD (a b : Ix3) := (((A.metricSmooth p a b) y hy).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have hS := (O.eventually_mem hy).mono (sym p)
  have vD (i : Ix3) :
      DifferentiableAt ℝ (fun z=>V p z i) y :=
    (((restActualSpatialAxisRead i).contDiff.contDiffAt.comp y
      ((vs p y hy).contDiffAt (O.mem_nhds hy))).differentiableAt (by simp))
  have E (i : Ix3) : horizontalSpatialAxis i=endUnitAxis i := by
    apply PiLp.ext
    intro j
    change (if j=i then (1:ℝ) else 0)=(if i=j then 1 else 0)
    by_cases E : i=j
    · subst j
      rfl
    · rw [ite_eq_right (show j≠i from fun h=>E h.symm),ite_eq_right E]
  simpa only [restActualWrittenVectorDivergence,normCutSpatialPartial,E] using
    actualHorizontal_density_divergence_true h (fun z i=>V p z i) y (A.metricPositive p y hy) hD hS vD

theorem rest_actual_written_vector_divergence_continuous
    (V : M→SpaceModel→SpaceModel)
    (vs : ∀ p,ContDiffOn ℝ ∞ (V p) (A.chart p).target)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (p : M) :
    ContinuousOn (restActualWrittenVectorDivergence A V p) (A.chart p).target := by
  let U := (A.chart p).target
  let O := (A.chart p).open_target
  let ρ := actualHorizontalChartDensity (A.metric p)
  have cd : ContDiffOn ℝ ∞ ρ U :=
    (actualMatrix_det_contDiffOn _ _ (A.metricSmooth p)).sqrt
      (fun y hy=>(A.metricPositive p y hy).ne')
  have cJ (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>ρ y*V p y i) U :=
    cd.mul ((restActualSpatialAxisRead i).contDiff.comp_contDiffOn (vs p))
  have C (i : Ix3) : ContinuousOn (fun y=>normCutSpatialPartial (fun z=>ρ z*V p z i) y i) U :=
    (((cJ i).fderiv_of_isOpen O (by simp : ∞+1≤∞)).clm_apply contDiffOn_const).continuousOn
  have Q := (continuousOn_finsetSum Finset.univ (fun (i : Ix3) _=>C i)).div cd.continuousOn
    (fun y hy=>(Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne')
  exact Q.congr (fun y hy=>by
    change restActualWrittenVectorDivergence A V p y=
      (∑ i : Ix3,normCutSpatialPartial (fun z=>actualHorizontalChartDensity (A.metric p) z*V p z i) y i)/
        actualHorizontalChartDensity (A.metric p) y
    rw [rest_actual_written_vector_divergence_is_true_density V vs sym p y hy]
    exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne').symm)

def restActualDivergenceField_of_physical_vector
    (V : M→SpaceModel→SpaceModel)
    (vs : ∀ p,ContDiffOn ℝ ∞ (V p) (A.chart p).target)
    (changes : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x))
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y) :
    RestActualSpatialDivergenceField A := by
  let D := fun x=>restActualWrittenVectorDivergence A V x (A.chart x x)
  have R (p x : M) (px : x∈(A.chart p).source) :
      restActualWrittenVectorDivergence A V p (A.chart p x)=D x :=
    rest_actual_ordinary_vector_divergence_recharts V vs changes smooth sym ⟨px,A.memSource x⟩
  refine ⟨V,vs,changes,D,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    let e := A.chart p
    have hp := A.memSource p
    have H := (rest_actual_written_vector_divergence_continuous V vs sym p) (e p) (e.map_source hp)
    have C := (H.continuousAt (e.open_target.mem_nhds (e.map_source hp))).comp
      ((e.continuousOn p hp).continuousAt (e.open_source.mem_nhds hp))
    exact C.congr ((e.open_source.eventually_mem hp).mono (fun x hx=>R p x hx))
  · intro p y hy
    have R' := R p ((A.chart p).symm y) ((A.chart p).map_target hy)
    rw [(A.chart p).right_inv hy] at R'
    rw [←R']
    exact rest_actual_written_vector_divergence_is_true_density V vs sym p y hy

#print axioms rest_actual_ordinary_vector_divergence_recharts
#print axioms restActualDivergenceField_of_physical_vector
end
end EMClassification.Tod3.RestHarmonic
