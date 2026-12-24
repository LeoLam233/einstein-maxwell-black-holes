import integration_tod3.SpinActualNativeNormalDiracJets
import integration_tod3.SpinActualNativeRegularizerDerivatives

/-! Real multiplier/current bridge for C30R eq:spin-energy. The
Dirac current is a genuine vector field of the same spinor, not
an independent first-jet input. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinB (h : SpatialCov2) (z : SpaceModel→Spin) (y : SpaceModel) : Tangent :=
  fun i=>hRe (clV (actualNativeSpinFrameRow h y i) (actualNativeCovariantDirac h z y)) (z y)

theorem actual_native_spin_scalar_axis_mul
    (p q : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    normCutSpatialPartial (fun y=>p y*q y) x i=
      normCutSpatialPartial p x i*q x+p x*normCutSpatialPartial q x i := by
  have B := (actual_native_scalar_hasAxisDeriv p x i hp).mul
    (actual_native_scalar_hasAxisDeriv q x i hq)
  simpa only [zero_smul,add_zero] using
    (actual_native_scalar_hasAxisDeriv (fun y=>p y*q y) x i (hp.mul hq)).unique B

theorem actual_native_spin_intrinsic_divergence_normal_axes
    (h : SpatialCov2) (x : SpaceModel) (W : SpaceModel→Tangent)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0) :
    actualHorizontalIntrinsicDivergence h W x=∑ i,normCutSpatialPartial (fun y=>W y i) x i := by
  have G (i k : Ix3) : normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i=0 := by
    simp [norm_original_true_spatial_Christoffel_axes,normal]
  simp only [actualHorizontalIntrinsicDivergence,G,zero_mul,Finset.sum_const_zero,add_zero]

theorem actual_native_spin_B_smooth
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (i : Ix3) :
    ContDiff ℝ ∞ (fun y=>actualNativeSpinB h z y i) := by
  obtain ⟨_,V⟩ := actual_native_spin_frames_smooth univ h
    (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y)
  have D (a : Fin 2) := actual_native_Dirac_components_smooth univ isOpen_univ h
    (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) z
    (fun a=>(hz a).contDiffOn) a
  exact contDiffOn_univ.mp (actual_native_hRe_components_smooth univ _ z
    (fun a=>actual_native_spin_clV_components_smooth univ _ _ (fun k=>V i k) D a)
    (fun a=>(hz a).contDiffOn))

theorem actual_native_spin_B_divergence
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (x : SpaceModel) :
    actualHorizontalIntrinsicDivergence h (actualNativeSpinB h z) x=
      hRe (actualNativeCovariantDirac h (actualNativeCovariantDirac h z) x) (z x)-
        sqSpin (actualNativeCovariantDirac h z x) := by
  obtain ⟨G,gp⟩ := actual_spin_coframe_gram_positive (h x) (sym x) (pos x)
  have det : 0<(h x).det := by rw [←G,Matrix.det_mul,Matrix.det_transpose]; exact mul_pos gp gp
  have S : ∀ᶠ y in 𝓝 x,(h y).transpose=h y :=
    Filter.Eventually.of_forall (fun y=>Matrix.ext fun a b=>sym y b a)
  have hd (a b : Ix3) := (H a b).differentiable (by simp) x
  have SB (i : Ix3) := (actual_native_spin_B_smooth h H sym pos z hz i).differentiable (by simp) x
  have df (a : Fin 2) := (contDiffOn_univ.mp (actual_native_Dirac_components_smooth univ isOpen_univ h
    (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) z
    (fun a=>(hz a).contDiffOn) a)).differentiable (by simp) x
  have J := actual_native_spin_Green_divergence univ isOpen_univ h x (mem_univ x)
    (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y)
    (actualNativeCovariantDirac h z) z df (fun a=>(hz a).differentiable (by simp) x)
  have E := actualHorizontal_density_divergence_true h (actualNativeSpinB h z) x det hd S SB
  simp only [actualHorizontal_axes_same_as_intrinsic] at E
  have Eq : (∑ i,normCutSpatialPartial (actualNativeSpinGreenCurrent h
      (actualNativeCovariantDirac h z) z i) x i)=_ := E
  rw [J] at Eq
  exact (mul_left_cancel₀ ((Real.sqrt_pos.2 det).ne' :
    actualHorizontalChartDensity h x≠0) Eq).symm

theorem actual_native_spin_B_at_normal
    (h : SpatialCov2) (x : SpaceModel) (z : SpaceModel→Spin)
    (F : actualSpinFrame (h x)=1) (A : ∀ i,actualNativeSpinConnection h i x=0) :
    actualNativeSpinB h z x=diracCurrent (z x) (fun i=>actualNativeSpinPartial i z x) := by
  funext i
  have V : actualNativeSpinFrameRow h x i=fun j=>(1:SpinRealMatrix) i j := by
    unfold actualNativeSpinFrameRow
    rw [F]
  unfold actualNativeSpinB diracCurrent
  rw [V,actual_Clifford_on_identity_frame,actual_native_normal_Dirac_first_read h x z F A]

theorem actual_native_spin_cov_norm_trace (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (i : Ix3) :
    normCutSpatialPartial (fun y=>sqSpin (z y)) x i=2*hRe (actualNativeSpinCov h i z x) (z x) := by
  rw [actual_native_spin_norm_partial z x i hz]
  change 2*hRe (actualNativeSpinPartial i z x) (z x)=_
  rw [actualNativeSpinCov,actual_spin_pair_add_left]
  have E (c : Tangent) (q : Spin) : hRe (writtenSpinConnection c q) q=0 := by
    unfold writtenSpinConnection
    spin_components
  rw [E,add_zero]

#print axioms actual_native_spin_B_smooth
#print axioms actual_native_spin_B_divergence
#print axioms actual_native_spin_cov_norm_trace
end
end EMClassification.Tod3.SpinClifford
