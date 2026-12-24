import integration_tod3.SpinActualMarkedEnergyVector
import integration_tod3.SpinActualMarkedCanonicalSourceBridge
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! C30R's global marked spin current is precisely the native
current in each actual chart, including either handedness.
Compact tests have zero global spin-divergence integral. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinRegularization
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_markedEnergyVector_reads_native_energy_current
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ) (p : M) {y : SpaceModel}
    (hy : y∈(A.chart p).target) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (sym : ∀ z∈(A.chart p).target,∀ a b,A.metric p z a b=A.metric p z b a)
    (pos : ∀ z∈(A.chart p).target,∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p z) w)
    (mark : F.coframe p=ᶠ[𝓝 y](fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z))) :
    let h := A.metric p
    let v := fun z=>nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ))
      (F.writtenSection ψ p z)
    (fun i=>F.markedSpinEnergyVector τ ψ p y i)=
      actualNativeSpinEnergyCurrent h v (τ ∘ (A.chart p).symm) y := by
  intro h v
  let e := A.chart p
  let u := F.writtenSection ψ p
  let L := actualSpinSignQuaternion σ
  have s2 : σ*σ=1 := by rcases hσ with E|E <;> norm_num [E]
  have Lu := (actual_spin_sign_quaternion_reads_oriented_rotation σ hσ).1
  have inv (z : SpaceModel) : nativeSpinQAction L (v z)=u z :=
    (actual_c30r_spin_quaternion_inverse_action L Lu (u z)).1
  have vs (a : Fin 2) : ContDiffOn ℝ ∞ (fun z=>v z a) e.target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj L) u
      contDiffOn_const (fun _=>contDiffOn_const) (Ψ p) a
  have vd (a : Fin 2) : DifferentiableAt ℝ (fun z=>v z a) y :=
    (((vs a) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have D := F.actual_marked_Dirac_matches_native_in_constant_orientation_germ p hy σ hσ sym pos mark v vd
  have D' : F.chartDirac p u y=σ • nativeSpinQAction L (actualNativeCovariantDirac h v y) := by
    rw [show u=(fun z=>nativeSpinQAction L (v z)) from (funext inv).symm]
    exact D
  have U : (fun z=>sqSpin (u z))=(fun z=>sqSpin (v z)) := by
    funext z
    rw [←inv z,actual_c30r_spin_quaternion_norm,Lu,one_mul]
  have G : F.markedNormCoordinateGradient ψ p y=WithLp.toLp 2 (actualNativeSpinGradU h v y) := by
    rw [F.markedNormCoordinateGradient_true_inverse_metric_read ψ Ψ p hy,U]
    rfl
  obtain ⟨E,_⟩ := F.actual_marked_frameGamma_of_constant_orientation p hy σ s2 sym pos mark
  have B : F.markedDiracBilinearCurrent ψ p y=actualNativeSpinB h v y := by
    funext i
    let w := actualNativeSpinFrameRow h y i
    let d := actualNativeCovariantDirac h v y
    have M : actualMarkedFrameRow (F.coframe p y) i=(actualSpinFrameOrientation σ).mulVec w := by
      unfold actualMarkedFrameRow
      rw [E]
      exact actual_marked_frame_row_constant_orientation (actualSpinFrame (h y)) σ i
    change hRe (clV (actualMarkedFrameRow (F.coframe p y) i) (F.chartDirac p u y)) (u y)=hRe (clV w d) (v y)
    rw [M,D',←inv y]
    have Q := map_smul (actualNativeCliffordOnSpin ((actualSpinFrameOrientation σ).mulVec w))
      σ (nativeSpinQAction L d)
    change clV ((actualSpinFrameOrientation σ).mulVec w) (σ • nativeSpinQAction L d)=
      σ • clV ((actualSpinFrameOrientation σ).mulVec w) (nativeSpinQAction L d) at Q
    have O := actual_spin_constant_orientation_Clifford_action σ hσ w d
    change clV ((actualSpinFrameOrientation σ).mulVec w) (nativeSpinQAction L d)=
      σ • nativeSpinQAction L (clV w d) at O
    rw [Q,O,smul_smul,s2,one_smul,actual_native_spin_quaternion_real_pair,Lu,one_mul]
  have Up : F.squaredNorm (ψ (e.symm y))=sqSpin (v y) :=
    (F.squaredNorm_writtenSection ψ p y hy).trans (congrFun U y)
  unfold markedSpinEnergyVector
  rw [G,B]
  unfold actualNativeSpinEnergyCurrent actualNativeSpinEnergyW actualNativeRegSpinA actualNativeRegSpinF
  unfold markedPhysicalSpinRegularizer
  rw [Up]
  funext i
  change (f (sqSpin (v y)) (τ (e.symm y)))⁻¹ ^2 *
    ((actualNativeSpinGradU h v y) i+2*(actualNativeSpinB h v y) i)=
    (1/(f (sqSpin (v y)) (τ (e.symm y)))^2)*
      ((actualNativeSpinGradU h v y) i+2*(actualNativeSpinB h v y) i)
  rw [inv_pow,one_div]

def markedSpinEnergyDivergenceField
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τS : SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y) :
    RestActualSpatialDivergenceField A :=
  restActualDivergenceField_of_physical_vector (F.markedSpinEnergyVector τ ψ)
    (F.markedSpinEnergyVector_smooth τ ψ τS τ₀ Ψ)
    (fun _ _ _ h=>F.actual_markedSpinEnergyVector_pushes_true_chart_derivative τ ψ Ψ smooth h.1 h.2)
    smooth sym

theorem actual_markedEnergyVector_zero_off_physical_spin_support
    (F : ActualC30RMarkedSpinLift A) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    {p x : M} (hx : x∈(A.chart p).source) (off : x∉F.sectionSupport ψ) :
    F.markedSpinEnergyVector τ ψ p (A.chart p x)=0 := by
  let e := A.chart p
  let y := e x
  have T : y∈e.target := e.map_source hx
  have hS : IsClosed (F.sectionSupport ψ) := isClosed_closure
  have S : ∀ᶠ z in 𝓝 y,e.symm z∉F.sectionSupport ψ := by
    have H := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds T)).tendsto
    have Z : e.symm y∉F.sectionSupport ψ := by rwa [e.left_inv hx]
    exact H.eventually (hS.isOpen_compl.eventually_mem Z)
  have WW : F.writtenSection ψ p=ᶠ[𝓝 y](fun _=>0) := by
    filter_upwards [e.open_target.eventually_mem T,S] with z zT zo
    have P : ψ (e.symm z)=F.realZero (e.symm z) := not_ne_iff.mp (fun bad=>zo (subset_closure bad))
    unfold writtenSection
    rw [dite_eq_left zT,P]
    let c : WrittenChart A (e.symm z) := ⟨p,e.map_target zT⟩
    exact F.read_realZero c
  have GW : (fun z=>sqSpin (F.writtenSection ψ p z))=ᶠ[𝓝 y](fun _=>(0:ℝ)) :=
    WW.mono (fun z h=>by
      change sqSpin (F.writtenSection ψ p z)=0
      change F.writtenSection ψ p z=0 at h
      rw [h]
      simp [sqSpin,hRe])
  have grad0 : normCutSpatialPartial (fun z=>sqSpin (F.writtenSection ψ p z)) y=0 := by
    funext i
    unfold normCutSpatialPartial
    rw [GW.fderiv_eq,(hasFDerivAt_const (0:ℝ) y).fderiv]
    rfl
  have norm0 : F.markedNormCoordinateGradient ψ p y=0 := by
    rw [F.markedNormCoordinateGradient_true_inverse_metric_read ψ Ψ p T,grad0,Matrix.mulVec_zero]
    rfl
  have B0 : F.markedDiracBilinearCurrent ψ p y=0 := by
    funext i
    unfold markedDiracBilinearCurrent
    rw [WW.self_of_nhds]
    simp [hRe]
  change F.markedSpinEnergyVector τ ψ p y=0
  unfold markedSpinEnergyVector
  rw [norm0,B0]
  simp

#print axioms actual_markedEnergyVector_reads_native_energy_current
#print axioms actual_markedEnergyVector_zero_off_physical_spin_support
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
