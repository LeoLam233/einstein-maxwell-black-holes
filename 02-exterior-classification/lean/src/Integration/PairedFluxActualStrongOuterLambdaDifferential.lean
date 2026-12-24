import integration_tod3.SpinActualGrowingRimSameMarkedCurrent
import integration_tod3.PairedFluxActualOuterWeakFieldPrice

/-! C30R L4478,L4537: the same genuine square defining Λ is
differentiated in the actual h-frame. This is the quantitative
comparison of dP/N with dlogΛ, rather than assuming the latter
from the mere fact P/r and Λ/r tend to one. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinRigidity
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_outer_same_lambda_square_true_frame_derivative
    (h : SpatialCov2) (Λ P b a j : SpaceModel→ℝ) (y : SpaceModel)
    (G : (fun w=>(Λ w)^2)=ᶠ[𝓝 y](fun w=>(P w)^2+(b w)^2+(a w)^2+(j w)^2-1))
    (Ld : DifferentiableAt ℝ Λ y) (Pd : DifferentiableAt ℝ P y) (bd : DifferentiableAt ℝ b y)
    (ad : DifferentiableAt ℝ a y) (jd : DifferentiableAt ℝ j y) :
    Λ y • actualNativeFrameD h Λ y=
      P y • actualNativeFrameD h P y+b y • actualNativeFrameD h b y+
      a y • actualNativeFrameD h a y+j y • actualNativeFrameD h j y := by
  have R (g : SpaceModel→ℝ) (d : DifferentiableAt ℝ g y) :
    HasFDerivAt (fun w=>(g w)^2) ((2*g y) • fderiv ℝ g y) y := by
    have D := d.hasFDerivAt.mul d.hasFDerivAt
    convert D using 1
    · funext w
      rw [pow_two,Pi.mul_apply]
    · ext u
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      ring
  have E := ((((R P Pd).add (R b bd)).add (R a ad)).add (R j jd)).sub_const 1
  have G' := G.fderiv_eq.trans E.fderiv
  rw [(R Λ Ld).fderiv] at G'
  let c (f : SpaceModel→ℝ) := normCutSpatialPartial f y
  have J : Λ y • c Λ=P y • c P+b y • c b+a y • c a+j y • c j := by
    funext i
    have p := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) G'
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at p
    change Λ y*c Λ i=P y*c P i+b y*c b i+a y*c a i+j y*c j i
    unfold c normCutSpatialPartial
    linarith only [p]
  change Λ y • ((actualSpinFrame (h y)).transpose.mulVec (c Λ))=
    P y • ((actualSpinFrame (h y)).transpose.mulVec (c P))+
      b y • ((actualSpinFrame (h y)).transpose.mulVec (c b))+
      a y • ((actualSpinFrame (h y)).transpose.mulVec (c a))+
      j y • ((actualSpinFrame (h y)).transpose.mulVec (c j))
  simp only [←Matrix.mulVec_smul,←Matrix.mulVec_add,J]

theorem actual_outer_same_lambda_derivative_rate_erases_signed_error
    {X : Type*} {l : Filter X} (Λ N P b a j : X→ℝ) (dΛ dP dB dA dJ E : X→V3)
    (G : ∀ᶠ x in l,0<Λ x ∧ 0<N x ∧
      Λ x • dΛ x=P x • dP x+b x • dB x+a x • dA x+j x • dJ x)
    (ratio : Tendsto (fun x=>Λ x/N x) l (𝓝 1))
    (LPN : Tendsto (fun x=>Λ x-P x) l (𝓝 0))
    (LNN : Tendsto (fun x=>Λ x-N x) l (𝓝 0))
    (pc₀ : ∃ K : ℝ,0≤K ∧ ∀ᶠ x in l,sq3 ((N x)⁻¹ • dP x)≤K)
    (Lbc : Tendsto (fun x=>(b x/Λ x) • dB x) l (𝓝 0))
    (Lac : Tendsto (fun x=>(a x/Λ x) • dA x) l (𝓝 0))
    (Ljc : Tendsto (fun x=>(j x/Λ x) • dJ x) l (𝓝 0))
    (LE : Tendsto (fun x=>Λ x • (E x-(N x)⁻¹ • dP x)) l (𝓝 0)) :
    Tendsto (fun x=>Λ x • E x-dΛ x) l (𝓝 0) := by
  let P₀ := fun x=>(N x)⁻¹ • dP x
  let D := fun x=>(Λ x-P x)*(Λ x/N x)⁻¹+(Λ x-N x)
  have R := ratio.inv₀ (one_ne_zero : (1:ℝ)≠0)
  simp only [inv_one] at R
  have DL : Tendsto D l (𝓝 0) := by
    simpa only [zero_mul,zero_add] using (LPN.mul R).add LNN
  obtain ⟨K,K₀,KB⟩ := pc₀
  have pp (i : Ix3) : ∀ᶠ x in l,|P₀ x i|≤Real.sqrt K := by
    filter_upwards [KB] with x T
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((actual_outer_sq3_component_le _ _).trans T)
  have Z : Tendsto (fun x=>D x • P₀ x) l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact zero_times_bounded DL (pp i)
  have X := ((((LE.add Z).sub Lbc).sub Lac).sub Ljc)
  simp only [add_zero,sub_zero] at X
  apply X.congr'
  filter_upwards [G] with x h
  have A' (i : Ix3) : Λ x*dΛ x i=P x*dP x i+b x*dB x i+a x*dA x i+j x*dJ x i :=
    congrFun h.2.2 i
  funext i
  simp only [D,P₀,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have N0 := h.2.1.ne'
  have L0 := h.1.ne'
  field_simp [N0,L0]
  linear_combination N x*A' i

#print axioms actual_outer_same_lambda_square_true_frame_derivative
#print axioms actual_outer_same_lambda_derivative_rate_erases_signed_error
end
end EMClassification.Tod3.SpinEnd