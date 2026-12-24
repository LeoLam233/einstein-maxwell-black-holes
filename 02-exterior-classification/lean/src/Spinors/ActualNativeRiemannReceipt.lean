import integration_tod3.SpinActualNativeFrameCurvature
import TOD2_NORM_INTRINSIC_CURVATURE_PRICE_R3
import TOD2_NORM_CUT_CONNECTION_GERM

/-! The native curvature matrix is the same true intrinsic Riemann
operator already used by the original Gauss reduction, slot for slot.
In the orthonormal spin frame its matrix is the proven conjugate. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_Gamma_Riemann_matrix_read
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sym : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (i j k l : Ix3) :
    actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x l k=
      normCutIntrinsicR (normCutIntrinsicGamma h) x (endUnitAxis i) (endUnitAxis j) (endUnitAxis k) l := by
  let Γ := normCutIntrinsicGamma h
  let a := endUnitAxis
  have reg (p q : Ix3) : DifferentiableAt ℝ (fun y=>Γ y (a p) (a q)) x :=
    (norm_cut_intrinsic_connection_actual_smooth_at h Ω O H
      (fun y hy=>actual_native_spin_h_det_unit (h y) (sym y hy) (pos y hy))
      x (a p) (a q) hx).differentiableAt (by simp)
  have der (p q s : Ix3) :
      (fderiv ℝ (fun y=>Γ y (a p) (a q)) x (a s)) l=
        fderiv ℝ (fun y=>Γ y (a p) (a q) l) x (a s) := by
    let ev : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) l
    have hv := ev.hasFDerivAt.comp x (reg p q).hasFDerivAt
    exact (congrArg (fun z : SpaceModel→L[ℝ]ℝ=>z (a s)) hv.fderiv).symm
  have Q (p q r : Ix3) :
      Γ x (a p) (Γ x (a q) (a r)) l=
        (actualNativeSpinGamma h p x*actualNativeSpinGamma h q x) l r := by
    rw [show Γ x (a p) (Γ x (a q) (a r)) l=
      ∑ m,Γ x (a p) (a m) l*Γ x (a q) (a r) m from
        norm_cut_intrinsic_Gamma_right_slots h x (Γ x (a q) (a r)) p l,Matrix.mul_apply]
    rfl
  unfold normCutIntrinsicR
  change actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x l k=
    (fderiv ℝ (fun y=>Γ y (a j) (a k)) x (a i)) l-
    (fderiv ℝ (fun y=>Γ y (a i) (a k)) x (a j)) l+
    Γ x (a i) (Γ x (a j) (a k)) l-Γ x (a j) (Γ x (a i) (a k)) l
  rw [der,der,Q,Q]
  change (actualNativeSpinPartialMatrix (actualNativeSpinGamma h j) i x l k-
      actualNativeSpinPartialMatrix (actualNativeSpinGamma h i) j x l k)+
    ((actualNativeSpinGamma h i x*actualNativeSpinGamma h j x) l k-
      (actualNativeSpinGamma h j x*actualNativeSpinGamma h i x) l k)=
      actualNativeSpinPartialMatrix (actualNativeSpinGamma h j) i x l k-
      actualNativeSpinPartialMatrix (actualNativeSpinGamma h i) j x l k+
      (actualNativeSpinGamma h i x*actualNativeSpinGamma h j x) l k-
      (actualNativeSpinGamma h j x*actualNativeSpinGamma h i x) l k
  abel

def actualNativeOriginalRiemannMatrix (h : SpatialCov2) (i j : Ix3) (x : SpaceModel) :
    SpinRealMatrix := fun l k=>normCutIntrinsicR (normCutIntrinsicGamma h) x
      (endUnitAxis i) (endUnitAxis j) (endUnitAxis k) l

theorem actual_native_spin_frameCurvature_original_Riemann
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sym : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (i j : Ix3) :
    actualNativeSpinMatrixCurvature (actualNativeSpinConnection h) i j x=
      actualSpinCoframe (h x)*actualNativeOriginalRiemannMatrix h i j x*
        actualSpinFrame (h x) := by
  have E : actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x=
      actualNativeOriginalRiemannMatrix h i j x := by
    ext l k
    exact actual_native_spin_Gamma_Riemann_matrix_read Ω O h x hx H sym pos i j k l
  rw [←E]
  exact actual_native_spin_frameCurvature_conjugates Ω O h H sym pos i j x hx

#print axioms actual_native_spin_Gamma_Riemann_matrix_read
#print axioms actual_native_spin_frameCurvature_original_Riemann
end
end EMClassification.Tod3.SpinClifford
