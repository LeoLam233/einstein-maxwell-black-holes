import integration_tod3.SpinActualMarkedOrientationDiracAlgebra

/-! Return the true global marked Dirac to the same native
Cholesky operator previously proved elliptic, even on a
negative-handed chart. The marking is imposed only as the
actual coframe germ at the given point. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_frameGamma_of_constant_orientation
    (F : ActualC30RMarkedSpinLift A) (p : M) {x : SpaceModel} (hx : x∈(A.chart p).target)
    (σ : ℝ) (hσ : σ*σ=1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (marked : F.coframe p=ᶠ[𝓝 x](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y))) :
    (F.coframe p x)⁻¹=actualPhysicalOrientedSpinFrame σ (A.metric p x) ∧
    ∀ i,F.frameGamma p i x=actualSpinFrameOrientation σ*actualNativeSpinConnection (A.metric p) i x*
      actualSpinFrameOrientation σ := by
  let D := actualSpinFrameOrientation σ
  let P₀ := fun y=>actualSpinCoframe (A.metric p y)
  let Q₀ := actualSpinFrame (A.metric p x)
  let P := F.coframe p
  have pp : P x=D*P₀ x := marked.self_of_nhds
  have left : P x*(Q₀*D)=1 := by
    rw [pp]
    exact (actual_same_metric_oriented_frame_pair σ hσ (A.metric p x) (sym x hx) (pos x hx)).1
  have inv : (P x)⁻¹=Q₀*D := by
    calc
      _=(P x)⁻¹*(P x*(Q₀*D)) := by rw [left,Matrix.mul_one]
      _=_ := by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (F.coframe_rank_in_own_target p hx),
        Matrix.one_mul]
  have C := (actual_native_spin_frames_smooth (A.chart p).target (A.metric p) (A.metricSmooth p) sym pos).1
  have Pdiff (a b : Ix3) : DifferentiableAt ℝ (fun y=>P₀ y a b) x :=
    ((C a b x hx).contDiffAt ((A.chart p).open_target.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨inv,fun i=>?_⟩
  have der : actualNativeSpinPartialMatrix P i x=D*actualNativeSpinPartialMatrix P₀ i x := by
    rw [actual_native_spin_PartialMatrix_germ marked i]
    change actualNativeSpinPartialMatrix (fun y=>D*P₀ y) i x=_
    rw [actual_native_spin_PartialMatrix_mul (fun _=>D) P₀ i x (fun _ _=>differentiableAt_const _) Pdiff,
      actual_native_spin_PartialMatrix_const,Matrix.zero_mul,zero_add]
  change (P x*actualNativeSpinGamma (A.metric p) i x-actualNativeSpinPartialMatrix P i x)*(P x)⁻¹=
    D*((P₀ x*actualNativeSpinGamma (A.metric p) i x-actualNativeSpinPartialMatrix P₀ i x)*Q₀)*D
  rw [inv,der,pp]
  noncomm_ring

theorem actual_marked_frame_row_constant_orientation
    (Q : SpinRealMatrix) (σ : ℝ) (i : Ix3) :
    (fun a=>(Q*actualSpinFrameOrientation σ) i a)=
      (actualSpinFrameOrientation σ).mulVec (fun a=>Q i a) := by
  funext a
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  have S : (actualSpinFrameOrientation σ).transpose=actualSpinFrameOrientation σ :=
    Matrix.diagonal_transpose _
  have E := congrArg (fun X : SpinRealMatrix=>X a j) S
  change actualSpinFrameOrientation σ j a=actualSpinFrameOrientation σ a j at E
  rw [E,mul_comm]

theorem actual_marked_Dirac_matches_native_in_constant_orientation_germ
    (F : ActualC30RMarkedSpinLift A) (p : M) {x : SpaceModel} (hx : x∈(A.chart p).target)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (marked : F.coframe p=ᶠ[𝓝 x](fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)))
    (u : SpaceModel→Spin) (ud : ∀ a,DifferentiableAt ℝ (fun y=>u y a) x) :
    let L := actualSpinSignQuaternion σ
    F.chartDirac p (fun y=>nativeSpinQAction L (u y)) x=
      σ • nativeSpinQAction L (actualNativeCovariantDirac (A.metric p) u x) := by
  let D := actualSpinFrameOrientation σ
  let L := actualSpinSignQuaternion σ
  let h := A.metric p
  let w := fun y=>nativeSpinQAction L (u y)
  have σ₂ : σ*σ=1 := by rcases hσ with a|a <;> rw [a] <;> norm_num
  obtain ⟨inv,Γ⟩ := F.actual_marked_frameGamma_of_constant_orientation p hx σ σ₂ sym pos marked
  have cov (i : Ix3) : F.frameSpinCov p i w x=nativeSpinQAction L (actualNativeSpinCov h i u x) := by
    unfold frameSpinCov
    rw [Γ i,actual_native_constant_orientation_spin_partial L u x i ud]
    have E := actual_spin_constant_orientation_connection_action σ hσ (actualNativeSpinConnection h i x) (u x)
    change nativeSpinQAction L (actualNativeSpinPartial i u x)+
      writtenSpinConnection (actualSpinSkewCoefficients (D*actualNativeSpinConnection h i x*D))
        (nativeSpinQAction L (u x))=nativeSpinQAction L (actualNativeSpinCov h i u x)
    rw [E,actualNativeSpinCov,actualNativeSpinFrameGamma]
    exact (map_add (actualNativeQuaternionActionLinear L) _ _).symm
  have row (i : Ix3) : actualMarkedFrameRow (F.coframe p x) i=D.mulVec (actualNativeSpinFrameRow h x i) := by
    unfold actualMarkedFrameRow actualNativeSpinFrameRow
    rw [inv]
    exact actual_marked_frame_row_constant_orientation (actualSpinFrame (h x)) σ i
  have K : actualNativeCovariantDirac h u x=∑ i,clV (actualNativeSpinFrameRow h x i)
      (actualNativeSpinCov h i u x) := rfl
  change F.chartDirac p w x=_
  rw [K,chartDirac]
  have map := map_sum (actualNativeQuaternionActionLinear L)
    (fun i=>clV (actualNativeSpinFrameRow h x i) (actualNativeSpinCov h i u x)) Finset.univ
  change nativeSpinQAction L (∑ i,clV (actualNativeSpinFrameRow h x i) (actualNativeSpinCov h i u x))=
    ∑ i,nativeSpinQAction L (clV (actualNativeSpinFrameRow h x i) (actualNativeSpinCov h i u x)) at map
  rw [map,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [row i,cov i]
  exact actual_spin_constant_orientation_Clifford_action σ hσ _ _

#print axioms actual_marked_frameGamma_of_constant_orientation
#print axioms actual_marked_Dirac_matches_native_in_constant_orientation_germ
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford