import integration_tod3.SpinActualMarkedRegularizingSource
import integration_tod3.SpinActualNativeArbitraryPairedSubtraction
import integration_tod3.SpinActualMarkedOrientationDirac

/-! The locally written canonical spin-energy source is exactly
the same marked global Dirac and physical scalar gradient norm.
Orientation may be either sign; neither choosing a chart nor
passing to its canonical spinor changes a norm or regularizer. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization SpinEnd
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

theorem actual_nativeFrameD_sum_rows (h : SpatialCov2) (u : SpaceModel→ℝ) (y : SpaceModel) :
    actualNativeFrameD h u y =
      ∑ i,(fderiv ℝ u y (endUnitAxis i)) • (fun a=>actualSpinFrame (h y) i a) := by
  funext a
  simp only [actualNativeFrameD,actualNativeFrameCovector,normCutSpatialPartial,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

theorem actual_orientation_diagonal_preserves_gradient_dot
    (σ : ℝ) (hσ : σ*σ=1) (v : Tangent) :
    dot ((actualSpinFrameOrientation σ).mulVec v) ((actualSpinFrameOrientation σ).mulVec v)=dot v v := by
  have eq (a : Ix3) : (actualSpinFrameOrientation σ).mulVec v a=(if a=0 then σ else 1)*v a := by
    classical
    unfold actualSpinFrameOrientation Matrix.mulVec dotProduct
    simp [Matrix.diagonal_apply]
  unfold dot
  rw [eq 0,eq 1,eq 2]
  have h1 : (1:Ix3)≠0 := by decide
  have h2 : (2:Ix3)≠0 := by decide
  simp only [ite_true,ite_eq_right h1,ite_eq_right h2,one_mul]
  nlinarith only [congrArg (fun r : ℝ=>r*(v 0*v 0)) hσ]

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_nativeScalarGradient_is_oriented_canonical
    (F : ActualC30RMarkedSpinLift A) (p : M) (y : SpaceModel) (u : SpaceModel→ℝ)
    (σ : ℝ)
    (frame : (F.coframe p y)⁻¹=actualSpinFrame (A.metric p y)*actualSpinFrameOrientation σ) :
    F.nativeScalarGradient p u y=(actualSpinFrameOrientation σ).mulVec (actualNativeFrameD (A.metric p) u y) := by
  rw [actual_nativeFrameD_sum_rows]
  let N := actualSpinFrameOrientation σ
  let P := actualSpinFrame (A.metric p y)
  let T : Tangent→ₗ[ℝ]Tangent := {
    toFun := N.mulVec
    map_add' := Matrix.mulVec_add _
    map_smul' := by intro a v; simp only [RingHom.id_apply,Matrix.mulVec_smul] }
  change (∑ i,(fderiv ℝ u y (endUnitAxis i)) • actualMarkedFrameRow (F.coframe p y) i)=
    T (∑ i,(fderiv ℝ u y (endUnitAxis i)) • (fun a=>P i a))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1
  unfold actualMarkedFrameRow
  rw [frame]
  exact actual_marked_frame_row_constant_orientation P σ i

theorem actual_written_canonical_energy_source_is_same_marked_section
    (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (ψ : ∀ x,F.PhysicalFiber x) (ψs : F.SmoothSection ψ) (τ : M→ℝ)
    {p x : M} (px : x∈(A.chart p).source)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)))
    (τs : SmoothRealScalar A τ) :
    let y := A.chart p x
    let v := fun w=>nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ))
      (F.writtenSection ψ p w)
    let h := A.metric p
    let tau := τ ∘ (A.chart p).symm
    let a := 1/(f (F.squaredNorm (ψ x)) (τ x))^2
    let dτ := F.actualOwnScalarGradient τ x
    actualNativeFrameSpinEnergySource h v tau y=
      a*(2*F.squaredNorm (F.physicalDirac ψ x)+(4/3)*dot dτ dτ+
        actualNativeFullScalarCurvature h y/2*(τ x)^2) := by
  intro y v h tau a dτ
  let e := A.chart p
  let c : WrittenChart A x := ⟨p,px⟩
  let L := actualSpinSignQuaternion σ
  let w := F.writtenSection ψ p
  have s2 : σ*σ=1 := by rcases hσ with E|E <;> norm_num [E]
  have Lu := (actual_spin_sign_quaternion_reads_oriented_rotation σ hσ).1
  have yT := e.map_source px
  have inv (z : SpaceModel) : nativeSpinQAction L (v z)=w z :=
    (actual_c30r_spin_quaternion_inverse_action L Lu (w z)).1
  have ws (b : Fin 2) := ψs p b
  have vs (b : Fin 2) : ContDiffOn ℝ ∞ (fun z=>v z b) e.target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj L) w
      contDiffOn_const (fun _=>contDiffOn_const) ws b
  have vd (b : Fin 2) : DifferentiableAt ℝ (fun z=>v z b) y :=
    (((vs b) y yT).contDiffAt (e.open_target.mem_nhds yT)).differentiableAt (by simp)
  have hd := F.actual_marked_Dirac_matches_native_in_constant_orientation_germ p yT σ hσ sym pos mark v vd
  have HD : F.read c (F.physicalDirac ψ x)=σ • nativeSpinQAction L (actualNativeCovariantDirac h v y) := by
    rw [F.physicalDirac_reads_in_actual_chart_at_point ψ px smooth (F.smooth_is_C1 ψs)]
    change F.chartDirac p w y=_
    rw [show w=(fun z=>nativeSpinQAction L (v z)) from (funext inv).symm]
    exact hd
  have DN : F.squaredNorm (F.physicalDirac ψ x)=sqSpin (actualNativeCovariantDirac h v y) := by
    rw [F.squaredNorm_same_true_frame c,HD,actual_true_sqSpin_real_mul,
      actual_c30r_spin_quaternion_norm,Lu,one_mul,show σ^2=1 by simpa only [pow_two] using s2,one_mul]
  have PN : F.squaredNorm (ψ x)=sqSpin (v y) := by
    rw [F.squaredNorm_same_true_frame c,←F.writtenSection_at_actual_point ψ px]
    change sqSpin (w y)=_
    rw [←inv y,actual_c30r_spin_quaternion_norm,Lu,one_mul]
  obtain ⟨E,_⟩ := F.actual_marked_frameGamma_of_constant_orientation p yT σ s2 sym pos mark
  have D₀ := F.actual_marked_nativeScalarGradient_is_oriented_canonical p y tau σ E
  have Dot₀ := actual_orientation_diagonal_preserves_gradient_dot σ s2 (actualNativeFrameD h tau y)
  have GP := F.actual_marked_scalar_gradient_square_reads_same_actual_chart τ τs (A.memSource x) px
  change dot dτ dτ=dot (F.nativeScalarGradient p tau y) (F.nativeScalarGradient p tau y) at GP
  rw [D₀,Dot₀] at GP
  have τread : tau y=τ x := congrArg τ (e.left_inv px)
  unfold actualNativeFrameSpinEnergySource actualNativeRegSpinA actualNativeRegSpinF
  dsimp only
  rw [←DN,←PN,←GP,τread]

#print axioms actual_marked_nativeScalarGradient_is_oriented_canonical
#print axioms actual_written_canonical_energy_source_is_same_marked_section
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
