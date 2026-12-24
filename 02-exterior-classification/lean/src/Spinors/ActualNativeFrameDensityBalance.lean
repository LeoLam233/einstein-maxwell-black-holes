import integration_tod3.SpinActualNativeGammaSmooth
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4

/-! The density price in the physical Dirac Green current is not
formal: it is the actual Levi-Civita divergence of the actual dual
orthonormal frame, expressed with the same induced h and volume. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

def actualNativeSpinFrameRow (h : SpatialCov2) (x : SpaceModel) (i : Ix3) : Tangent :=
  fun a=>actualSpinFrame (h x) i a
def actualNativeSpinFrameRowPartial (h : SpatialCov2) (x : SpaceModel) (i : Ix3) : Tangent :=
  fun a=>actualNativeSpinPartialMatrix (fun y=>actualSpinFrame (h y)) i x i a
def actualNativeSpinFrameGamma (h : SpatialCov2) (x : SpaceModel) (i : Ix3) : Tangent :=
  actualSpinSkewCoefficients (actualNativeSpinConnection h i x)

theorem actual_native_spin_frame_density_balance
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) :
    (∑ i : Ix3,(normCutSpatialPartial (actualHorizontalChartDensity h) x i • actualNativeSpinFrameRow h x i+
      actualHorizontalChartDensity h x • actualNativeSpinFrameRowPartial h x i+
      actualHorizontalChartDensity h x •
        actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i)))=0 := by
  let F := actualSpinFrame (h x)
  let P := actualSpinCoframe (h x)
  let A := fun i=>actualNativeSpinConnection h i x
  let D := fun i=>actualNativeSpinPartialMatrix (fun y=>actualSpinFrame (h y)) i x
  let Γ := fun i=>actualNativeSpinGamma h i x
  let ρ := actualHorizontalChartDensity h x
  let dρ := fun i=>normCutSpatialPartial (actualHorizontalChartDensity h) x i
  have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  have hsym : ∀ᶠ y in 𝓝 x,(h y).transpose=h y :=
    nb.mono (fun y hy=>Matrix.ext fun a b=>sym y hy b a)
  have hc (a b : Ix3) : DifferentiableAt ℝ (fun y=>h y a b) x :=
    ((H a b).contDiffAt nb).differentiableAt (by simp)
  obtain ⟨G,T⟩ := actual_spin_coframe_gram_positive (h x) (sym x hx) (pos x hx)
  have det : 0<(h x).det := by
    rw [←G,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos T T
  have dR (i : Ix3) : dρ i=ρ*(∑ j : Ix3,Γ j j i) := by
    have S := actualHorizontal_intrinsic_trace_from_metric_derivative h x i hsym
    change (∑ j : Ix3,Γ j j i)=(1/2)*(∑ j : Ix3,actualHorizontalRaisedMetricDirectional h x i j j) at S
    have Q := (actualHorizontal_density_chart_partial h x i det hc).2
    change dρ i=(ρ/2)*(∑ j : Ix3,actualHorizontalRaisedMetricDirectional h x i j j) at Q
    rw [Q,S]
    ring
  have I : F*P=1 := (actual_spin_coframe_dual_exact (h x) (sym x hx) (pos x hx)).2
  have AS (i : Ix3) : (A i).transpose+A i=0 :=
    (actual_native_same_h_produces_spin_connection Ω O h x hx H sym pos i).1
  have AJ (i : Ix3) : F*A i=D i+Γ i*F := by
    have V := (actual_native_same_h_produces_spin_connection Ω O h x hx H sym pos i).2
    change A i=P*(D i+Γ i*F) at V
    rw [V,←Matrix.mul_assoc,I,Matrix.one_mul]
  have Aanti (i a b : Ix3) : A i b a= -A i a b := by
    have W := congrArg (fun M : SpinRealMatrix=>M a b) (AS i)
    change A i b a+A i a b=0 at W
    linarith only [W]
  have row (i a : Ix3) : (F*A i) i a=
      -actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i) a := by
    have W := congrFun (actual_skew_coefficients_read_frame_contact (A i) (AS i) (fun b=>F i b)) a
    change (A i).mulVec (fun b=>F i b) a=
      actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i) a at W
    rw [←W,Matrix.mul_apply,Matrix.mulVec,dotProduct,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun b _=>by rw [Aanti i a b]; ring)
  have vdot (i a : Ix3) : D i i a+
      actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i) a =
        -(Γ i*F) i a := by
    have J := congrArg (fun M : SpinRealMatrix=>M i a) (AJ i)
    change (F*A i) i a=D i i a+(Γ i*F) i a at J
    rw [row i a] at J
    linarith only [J]
  funext a
  simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  change (∑ i : Ix3,(dρ i*F i a+ρ*D i i a+
    ρ*actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i) a))=0
  have E (i : Ix3) : dρ i*F i a+ρ*D i i a+
      ρ*actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i) a=
        ρ*(∑ j : Ix3,Γ j j i*F i a)-ρ*(∑ j : Ix3,Γ i i j*F j a) := by
    have S : (Γ i*F) i a=∑ j : Ix3,Γ i i j*F j a := by rw [Matrix.mul_apply]
    calc
      _ = dρ i*F i a+ρ*(D i i a+
          actualRotationAction (actualNativeSpinFrameGamma h x i) (actualNativeSpinFrameRow h x i) a) := by
        ring
      _ = _ := by
        rw [vdot i a,dR i,S]
        simp only [mul_assoc,Finset.sum_mul,mul_neg]
        ring
  simp_rw [E,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j : Ix3=>Γ j j i*F i a),sub_self]

#print axioms actual_native_spin_frame_density_balance
end
end EMClassification.Tod3.SpinClifford
