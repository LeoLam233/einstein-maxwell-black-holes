import integration_tod3.SpinActualNativeNormalDiracJets

/-! In an arbitrary actual metric chart the derivative of the dual
frame row is exactly compensated by the written Spin(3) connection.
This lets the physical Dirac square be computed without mistaking
normal coordinates around one point for a normal chart everywhere. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeCliffordOnSpin (v : Tangent) : Spin→ₗ[ℝ] Spin where
  toFun := clV v
  map_add' := fun z w=>by
    funext a
    fin_cases a <;> apply Complex.ext <;> spin_components
  map_smul' := fun r z=>by
    funext a
    fin_cases a <;> apply Complex.ext <;> spin_components

def actualNativeCliffordOnVector (z : Spin) : Tangent→ₗ[ℝ] Spin where
  toFun := fun v=>clV v z
  map_add' := fun v w=>by
    funext a
    fin_cases a <;> apply Complex.ext <;> spin_components
  map_smul' := fun r v=>by
    funext a
    fin_cases a <;> apply Complex.ext <;> spin_components

def actualNativeSpinLiftLinear (a : Tangent) : Spin→ₗ[ℝ] Spin where
  toFun := writtenSpinConnection a
  map_add' := fun z w=>by
    funext i
    fin_cases i <;> apply Complex.ext <;> unfold writtenSpinConnection <;> spin_components
  map_smul' := fun r z=>by
    funext i
    fin_cases i <;> apply Complex.ext <;> unfold writtenSpinConnection <;> spin_components

theorem actual_native_spin_cov_Clifford_Leibniz
    (h : SpatialCov2) (v : SpaceModel→Tangent) (z : SpaceModel→Spin)
    (x : SpaceModel) (i : Ix3)
    (vd : ∀ a,DifferentiableAt ℝ (fun y=>v y a) x)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeSpinCov h i (fun y=>clV (v y) (z y)) x=
      clV (actualNativeTangentPartial i v x+
        actualRotationAction (actualNativeSpinFrameGamma h x i) (v x)) (z x)+
      clV (v x) (actualNativeSpinCov h i z x) := by
  let A := actualNativeSpinFrameGamma h x i
  let dv := actualNativeTangentPartial i v x
  let dz := actualNativeSpinPartial i z x
  have J := (actual_native_spin_clifford_deriv v z x i vd zd).2
  have L := actual_lift_clifford_commutator A (v x) (z x)
  have V : clV (dv+actualRotationAction A (v x)) (z x)=
      clV dv (z x)+clV (actualRotationAction A (v x)) (z x) :=
    (actualNativeCliffordOnVector (z x)).map_add _ _
  have Z : clV (v x) (dz+writtenSpinConnection A (z x))=
      clV (v x) dz+clV (v x) (writtenSpinConnection A (z x)) :=
    (actualNativeCliffordOnSpin (v x)).map_add _ _
  unfold actualNativeSpinCov
  rw [J]
  change (clV dv (z x)+clV (v x) dz)+writtenSpinConnection A (clV (v x) (z x))=_
  rw [V,Z,←L]
  abel

theorem actual_native_frame_row_LeviCivita_rule
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sym : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (i j : Ix3) :
    actualNativeTangentPartial i (fun y=>actualNativeSpinFrameRow h y j) x+
      actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x j)=
      -(∑ k : Ix3,actualNativeSpinGamma h i x j k • actualNativeSpinFrameRow h x k) := by
  let F := actualSpinFrame (h x)
  let P := actualSpinCoframe (h x)
  let A := actualNativeSpinConnection h i x
  let Γ := actualNativeSpinGamma h i x
  let D := actualNativeSpinPartialMatrix (fun y=>actualSpinFrame (h y)) i x
  have J : F*P=1 := (actual_spin_coframe_dual_exact (h x) (sym x hx) (pos x hx)).2
  have E := actual_native_same_h_produces_spin_connection Ω O h x hx H sym pos i
  have M : F*A=D+Γ*F := by
    have Q : A=P*(D+Γ*F) := E.2
    rw [Q,←Matrix.mul_assoc,J,Matrix.one_mul]
  have skew (a b : Ix3) : A b a= -A a b := by
    have Q := congrArg (fun T : SpinRealMatrix=>T a b) E.1
    change A b a+A a b=0 at Q
    linarith only [Q]
  have R (a : Ix3) : (F*A) j a=
      -actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x j) a := by
    have Q := congrFun (actual_skew_coefficients_read_frame_contact A E.1 (fun b=>F j b)) a
    change A.mulVec (fun b=>F j b) a=
      actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x j) a at Q
    rw [←Q,Matrix.mul_apply,Matrix.mulVec,dotProduct,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [skew a b]
    ring
  funext a
  have K := congrArg (fun T : SpinRealMatrix=>T j a) M
  change (F*A) j a=D j a+(Γ*F) j a at K
  rw [R] at K
  change D j a+actualRotationAction (actualNativeSpinFrameGamma h x i)
    (actualNativeSpinFrameRow h x j) a=-(∑ k : Ix3,Γ j k • actualNativeSpinFrameRow h x k) a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change D j a+actualRotationAction (actualNativeSpinFrameGamma h x i)
    (actualNativeSpinFrameRow h x j) a= -(∑ k : Ix3,Γ j k*F k a)
  rw [←Matrix.mul_apply]
  linarith only [K]

#print axioms actual_native_spin_cov_Clifford_Leibniz
#print axioms actual_native_frame_row_LeviCivita_rule
end
end EMClassification.Tod3.SpinClifford
