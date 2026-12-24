import integration_tod3.PairedFluxActualGlobalCompactSwitchStokes
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! The boundary contribution of the weak switched current is
the real derivative of the cutoff paired with the actual
continuous, locally Lipschitz current. No derivative of a
maximum occurs in this boundary contribution. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def ActualWrittenSwitchedField.cutoffDerivativePairing
    (W : ActualWrittenSwitchedField A) (c : M→ℝ) (x : M) : ℝ :=
  dot (fun i=>normCutSpatialPartial (c ∘ (A.chart x).symm) (A.chart x x) i)
    (actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x) (A.chart x x))

theorem ActualWrittenSwitchedField.actual_cutoffDerivativePairing_reads_written
    (W : ActualWrittenSwitchedField A) (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c)
    (p x : M) (hx : x∈(A.chart p).source) :
    W.cutoffDerivativePairing c x=
      dot (normCutSpatialPartial (c ∘ (A.chart p).symm) (A.chart p x))
        (actualNativeSwitchVector (W.left p) (W.right p) (W.E p) (W.J p) (A.chart p x)) := by
  let e := A.chart p
  let y := e x
  have hy : y∈e.target := e.map_source hx
  have D := ((cs p y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have P := W.actual_physical_cutoff_read_any_chart c p x hx D
  have S := W.actual_same_intrinsic_scalar x p x ⟨A.memSource x,hx⟩
  change W.readIntrinsic x=_ at S
  change c x*W.readIntrinsic x+W.cutoffDerivativePairing c x=
    c (e.symm (e x))*actualNativeSwitchIntrinsicDensity (A.metric p) (W.left p) (W.right p)
      (W.E p) (W.J p) y+
    dot (normCutSpatialPartial (c ∘ e.symm) y)
      (actualNativeSwitchVector (W.left p) (W.right p) (W.E p) (W.J p) y) at P
  rw [e.left_inv hx,S] at P
  exact add_left_cancel P

theorem ActualWrittenSwitchedField.actual_cutoffDerivativePairing_continuous
    (W : ActualWrittenSwitchedField A) (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) :
    Continuous (W.cutoffDerivativePairing c) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  let y := e x
  let β := c ∘ e.symm
  let J := actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x)
  let T := fun y=>dot (normCutSpatialPartial β y) (J y)
  have xs := A.memSource x
  have yt := e.map_source xs
  have B (i : Ix3) : ContinuousOn (fun y=>normCutSpatialPartial β y i) e.target :=
    ((((cs x).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞))).clm_apply contDiffOn_const).continuousOn
  let a := W.left x
  let b := W.right x
  have MX : (fun y=>max (a y) (b y))=(fun y=>(a y+b y+|a y-b y|)/2) := by
    funext z
    by_cases h : b z≤a z
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have j := le_of_lt (lt_of_not_ge h)
      rw [max_eq_right j,abs_of_nonpos (sub_nonpos.mpr j)]
      ring
  have CM : ContinuousOn (fun y=>max (a y) (b y)) e.target := by
    rw [MX]
    have cA := (W.smoothLeft x).continuousOn
    have cB := (W.smoothRight x).continuousOn
    exact ((cA.add cB).add (continuous_abs.comp_continuousOn (cA.sub cB))).div_const 2
  have Js (i : Ix3) : ContinuousOn (fun y=>J y i) e.target :=
    (CM.mul (W.smoothE x i).continuousOn).add (W.smoothJ x i).continuousOn
  have TC : ContinuousOn T e.target := by
    unfold T
    simp only [actual_native_spin_dot_as_sum]
    exact continuousOn_finsetSum _ (fun i _=>(B i).mul (Js i))
  have C : ContinuousAt (T ∘ e) x :=
    (TC.continuousAt (e.open_target.mem_nhds yt)).comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds xs))
  have E : W.cutoffDerivativePairing c=ᶠ[𝓝 x](T ∘ e) :=
    (e.open_source.eventually_mem xs).mono (fun u hu=>W.actual_cutoffDerivativePairing_reads_written c cs x u hu)
  exact C.congr_of_eventuallyEq E

theorem ActualWrittenSwitchedField.actual_cutoffDerivativePairing_off_support
    (W : ActualWrittenSwitchedField A) (c : M→ℝ) (x : M) (hx : x∉tsupport c) :
    W.cutoffDerivativePairing c x=0 := by
  have E := W.actual_physical_cutoff_off_support c x hx
  change c x*W.readIntrinsic x+W.cutoffDerivativePairing c x=0 at E
  simpa only [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_add] using E

theorem ActualWrittenSwitchedField.actual_cutoffDerivativePairing_integrable
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]
    (W : ActualWrittenSwitchedField A)
    (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) (cK : HasCompactSupport c) :
    Integrable (W.cutoffDerivativePairing c) A.volume := by
  let : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  apply (W.actual_cutoffDerivativePairing_continuous c cs).integrable_of_hasCompactSupport
  refine cK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra q
  exact hx (W.actual_cutoffDerivativePairing_off_support c x q)

#print axioms ActualWrittenSwitchedField.actual_cutoffDerivativePairing_reads_written
#print axioms ActualWrittenSwitchedField.actual_cutoffDerivativePairing_continuous
#print axioms ActualWrittenSwitchedField.actual_cutoffDerivativePairing_integrable
end
end EMClassification.Tod3.SwitchedFlux