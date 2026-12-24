import integration_tod3.SpinActualMarkedPhysicalEnergyBook
import integration_tod3.PairedFluxActualGenuineTestBoundaryPairing
import integration_tod3.PairedFluxBoundary

/-! Longitudinal cutoff pairing read in the actual local spatial
orthonormal frame. The direction is the true metric-raised
differential of the height, not a coordinate vector. In particular
the same direction is used for the scalar and the Dirac currents. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_native_spin_height_current_reads_true_frame
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ s : SpaceModel→ℝ) (y : SpaceModel)
    (sym : ∀ a b,h y a b=h y b a)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ a,DifferentiableAt ℝ (fun w=>z w a) y) :
    let a := actualNativeRegSpinA z τ y
    let d := actualNativeFrameD h s y
    dot (normCutSpatialPartial s y) (actualNativeSpinEnergyCurrent h z τ y)=
      a*(dot d (actualNativeFrameD h (fun w=>sqSpin (z w)) y)+
        2*hRe (clV d (actualNativeCovariantDirac h z y)) (z y)) := by
  intro a d
  let dz := actualNativeOrthoSpinFirst h z y
  have P : dot d (diracCurrent (z y) dz)=hRe (clV d (diracJet dz)) (z y) := by
    unfold diracCurrent
    spin_components
  have U : normJet (z y) dz=actualNativeFrameD h (fun w=>sqSpin (z w)) y :=
    (actual_native_ortho_norm_covector h z y Z).symm
  have D := actual_native_Dirac_reads_actual_orthonormal_first_jet h z y
  have C := actual_native_frame_energy_current_read h z y sym pos Z
  change actualNativeSpinEnergyW h z y=(actualSpinFrame (h y)).mulVec
    (normJet (z y) dz+(2:ℝ) • diracCurrent (z y) dz) at C
  unfold actualNativeSpinEnergyCurrent
  change dot (normCutSpatialPartial s y) (a • actualNativeSpinEnergyW h z y)=_
  rw [C,←Matrix.mulVec_smul,actual_native_coordinate_dot_reads_orthonormal_pair]
  change dot d (a • (normJet (z y) dz+(2:ℝ) • diracCurrent (z y) dz))=_
  rw [D,U]
  have B (k l : Tangent) : dot d (a • (k+(2:ℝ) • l))=a*(dot d k+2*dot d l) := by
    simp only [dot,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [B,P]

theorem actual_marked_spin_height_current_is_same_physical_pairing
    (F : ActualC30RMarkedSpinLift A) (τ s : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ss : restActualSpatialWrittenSmooth A s)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (p x : M) (px : x∈(A.chart p).source) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun w=>actualPhysicalOrientedSpinCoframe σ (A.metric p w))) :
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let z := fun w=>nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ)) (F.writtenSection ψ p w)
    let h := A.metric p
    let y := A.chart p x
    let d := actualNativeFrameD h (s ∘ (A.chart p).symm) y
    let a := actualNativeRegSpinA z (τ ∘ (A.chart p).symm) y
    J.pairing s x=a*(dot d (actualNativeFrameD h (fun w=>sqSpin (z w)) y)+
      2*hRe (clV d (actualNativeCovariantDirac h z y)) (z y)) := by
  intro J z h y d a
  let e := A.chart p
  let L := actualSpinSignQuaternion σ
  have yT : y∈e.target := e.map_source px
  have sy (w : SpaceModel) (wT : w∈e.target) (a b : Ix3) :
      h w a b=h w b a := congrFun (congrFun (sym p w wT) b) a
  have zs (a : Fin 2) : ContDiffOn ℝ ∞ (fun w=>z w a) e.target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj L)
      (F.writtenSection ψ p) contDiffOn_const (fun _=>contDiffOn_const) (Ψ p) a
  have zd (a : Fin 2) : DifferentiableAt ℝ (fun w=>z w a) y :=
    ((zs a y yT).contDiffAt (e.open_target.mem_nhds yT)).differentiableAt (by simp)
  rw [J.pairing_read_in_any_chart s ss p x px]
  let β := s ∘ e.symm
  have p0 : (fderiv ℝ β y) (J.vector p y)=
      dot (normCutSpatialPartial β y) (fun i=>J.vector p y i) := by
    rw [actual_native_spin_dot_as_sum]
    have e0 := sum_smul_endUnitAxis (J.vector p y)
    nth_rw 1 [←e0]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change J.vector p y i*normCutSpatialPartial β y i=_
    exact mul_comm _ _
  have J0 := F.actual_markedEnergyVector_reads_native_energy_current τ ψ Ψ p yT σ hσ sy (pos p) mark
  change (fun i=>J.vector p y i)=actualNativeSpinEnergyCurrent h z (τ ∘ e.symm) y at J0
  rw [p0,J0]
  exact actual_native_spin_height_current_reads_true_frame h z (τ ∘ e.symm) β y (sy y yT) (pos p y yT) zd

theorem actual_paired_scalar_height_reads_same_normal_flux
    (v w t s : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (ws : restActualSpatialWrittenSmooth A w) (ts : restActualSpatialWrittenSmooth A t)
    (ss : restActualSpatialWrittenSmooth A s) (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (p x : M) (px : x∈(A.chart p).source)
    (e z : Tangent)
    (ep : (fun i=>E.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec e)
    (zp : (fun i=>Z.vector p (A.chart p x) i)=
      (actualSpinFrame (A.metric p (A.chart p x))).mulVec z) :
    let d := actualNativeFrameD (A.metric p) (s ∘ (A.chart p).symm) (A.chart p x)
    (actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr).cutoffDerivativePairing s x=
      pairedNormalFlux ((v x)^2) ((w x)^2) (t x) (dot d e) (dot d z) := by
  intro d
  let W := actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr
  let c := A.chart p
  let y := c x
  let F := actualSpinFrame (A.metric p y)
  let g := normCutSpatialPartial (s ∘ c.symm) y
  let Q := (v x)^2+(w x)^2
  let L := max ((v x)^2-(w x)^2) (t x*Q)
  have read := W.actual_cutoffDerivativePairing_reads_written s ss p x px
  change W.cutoffDerivativePairing s x=dot g
    (max ((v (c.symm y))^2-(w (c.symm y))^2)
         (t (c.symm y)*((v (c.symm y))^2+(w (c.symm y))^2)) •
      ((2:ℝ) • (fun i=>E.vector p y i))+
      (-( (v (c.symm y))^2+(w (c.symm y))^2)) • (fun i=>Z.vector p y i)) at read
  rw [show c.symm y=x from c.left_inv px,ep,zp] at read
  change W.cutoffDerivativePairing s x=dot g (L • ((2:ℝ) • F.mulVec e)+(-Q) • F.mulVec z) at read
  rw [read,←Matrix.mulVec_smul,←Matrix.mulVec_smul,←Matrix.mulVec_smul,←Matrix.mulVec_add,
    actual_native_coordinate_dot_reads_orthonormal_pair]
  change dot d (L • ((2:ℝ) • e)+(-Q) • z)=pairedNormalFlux ((v x)^2) ((w x)^2) (t x) (dot d e) (dot d z)
  simp only [Q,L,pairedNormalFlux,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms actual_native_spin_height_current_reads_true_frame
#print axioms actual_marked_spin_height_current_is_same_physical_pairing
#print axioms actual_paired_scalar_height_reads_same_normal_flux
end
end EMClassification.Tod3.SwitchedFlux