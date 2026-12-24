import integration_tod3.SpinActualNativeConformalDirac

/-! The distinguished growing spinor has the precise original
amplitude and the conformal Dirac source, not an assumed rate.
The actual cutoff is harmless on a whole germ of the far tail. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeDistinguishedUnitSpin : Spin := ![1,0]
def actualNativeGrowingSpin (ℓ : SpaceModel→ℝ) (y : SpaceModel) : Spin :=
  (ℓ y:ℂ) • actualNativeDistinguishedUnitSpin
def actualNativeGrowingSpinCut (χ ℓ : SpaceModel→ℝ) (y : SpaceModel) : Spin :=
  (χ y:ℂ) • actualNativeGrowingSpin ℓ y

theorem actual_native_Dirac_spinor_germ (h : SpatialCov2) (x : SpaceModel)
    (z w : SpaceModel→Spin) (G : z=ᶠ[𝓝 x] w) :
    actualNativeCovariantDirac h z x=actualNativeCovariantDirac h w x := by
  have Gx := G.eq_of_nhds
  have P (i : Ix3) : actualNativeSpinPartial i z x=actualNativeSpinPartial i w x := by
    funext a
    have T : (fun y=>z y a)=ᶠ[𝓝 x] (fun y=>w y a) :=
      G.mono (fun _ e=>congrFun e a)
    exact congrArg (fun D : SpaceModel→L[ℝ]ℂ=>D (endUnitAxis i)) T.fderiv_eq
  unfold actualNativeCovariantDirac
  rw [Gx,show (fun i=>actualNativeSpinPartial i z x)=(fun i=>actualNativeSpinPartial i w x) from funext P]

theorem actual_native_growing_spin_squared_norm (ℓ : SpaceModel→ℝ) (x : SpaceModel) :
    sqSpin (actualNativeGrowingSpin ℓ x)=(ℓ x)^2 := by
  simp [actualNativeGrowingSpin,actualNativeDistinguishedUnitSpin,sqSpin,hRe,Pi.smul_apply,
    smul_eq_mul,pow_two]

theorem actual_native_growing_spin_conformal_source
    (h : SpatialCov2) (ℓ : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (lp : ∀ y,0<ℓ y) (x : SpaceModel) (ld : DifferentiableAt ℝ ℓ x) :
    actualNativeCovariantDirac h (actualNativeGrowingSpin ℓ) x=
      ((ℓ x)^2:ℝ) • actualNativeCovariantDirac (nativeSpinConformalMetric h ℓ)
        (fun _=>actualNativeDistinguishedUnitSpin) x := by
  have dx (a : Fin 2) : DifferentiableAt ℝ (fun y=>actualNativeGrowingSpin ℓ y a) x :=
    (Complex.ofRealCLM.differentiableAt.comp x ld).mul (differentiableAt_const _)
  have eq : actualNativeConformalSpinRescale ℓ (actualNativeGrowingSpin ℓ)=
      (fun _=>actualNativeDistinguishedUnitSpin) := by
    funext y
    change (((ℓ y)⁻¹:ℝ):ℂ) • ((ℓ y:ℂ) • actualNativeDistinguishedUnitSpin)=_
    rw [smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ (lp y).ne',Complex.ofReal_one,one_smul]
  have E := actual_native_Dirac_conformal_same_frame h ℓ H sy po lp x ld (actualNativeGrowingSpin ℓ) dx
  rw [eq] at E
  rw [E,smul_smul]
  have T : (ℓ x)^2*((ℓ x)⁻¹)^2=1 := by
    rw [←mul_pow,mul_inv_cancel₀ (lp x).ne',one_pow]
  rw [T,one_smul]

theorem actual_native_growing_spin_cut_far_receipt
    (h : SpatialCov2) (χ ℓ : SpaceModel→ℝ) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (lp : ∀ y,0<ℓ y) (x : SpaceModel) (ld : DifferentiableAt ℝ ℓ x)
    (far : ∀ᶠ y in 𝓝 x,χ y=1) :
    sqSpin (actualNativeGrowingSpinCut χ ℓ x)=(ℓ x)^2 ∧
    actualNativeCovariantDirac h (actualNativeGrowingSpinCut χ ℓ) x=
      ((ℓ x)^2:ℝ) • actualNativeCovariantDirac (nativeSpinConformalMetric h ℓ)
        (fun _=>actualNativeDistinguishedUnitSpin) x := by
  have G : actualNativeGrowingSpinCut χ ℓ=ᶠ[𝓝 x] actualNativeGrowingSpin ℓ :=
    far.mono (fun y fy=>by simp [actualNativeGrowingSpinCut,fy])
  constructor
  · rw [G.eq_of_nhds,actual_native_growing_spin_squared_norm]
  · rw [actual_native_Dirac_spinor_germ h x _ _ G]
    exact actual_native_growing_spin_conformal_source h ℓ H sy po lp x ld

#print axioms actual_native_growing_spin_squared_norm
#print axioms actual_native_growing_spin_conformal_source
#print axioms actual_native_growing_spin_cut_far_receipt
end
end EMClassification.Tod3.SpinClifford
