import integration_tod3.StationaryActualCanonicalLocalFamily
import integration_tod3.StationaryActualRealChartPrimitive

/-! Prescribe the original local real primitive at any s*≠1
without introducing a coordinate covariance side condition.
The difference is a real closed basic one-form. Its correction
has coefficient (1-s)/(1-s*) and hence vanishes at the original
angle. This stays inside the very same quadratic family. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci
open scoped ContDiff Topology
noncomputable section

theorem actual_chart_exterior_add_real_scale (p q : SpaceTimeModel→V4) (b : ℝ)
    (x : SpaceTimeModel) (dp : ∀ i,DifferentiableAt ℝ (fun y=>p y i) x)
    (dq : ∀ i,DifferentiableAt ℝ (fun y=>q y i) x) (i j : Ix) :
    realExteriorChart (fun y a=>p y a+b*q y a) x i j=
      realExteriorChart p x i j+b*realExteriorChart q x i j := by
  have dQ (a : Ix) : DifferentiableAt ℝ (fun y=>b*q y a) x :=
    (differentiableAt_const b).mul (dq a)
  have R (a d : Ix) : chartPartial (fun y=>p y a+b*q y a) x d=
      chartPartial (fun y=>p y a) x d+chartPartial (fun y=>b*q y a) x d :=
    actual_written_partial_add (fun y=>p y a) (fun y=>b*q y a) x d (dp a) (dQ a)
  unfold realExteriorChart
  dsimp only
  rw [R j i,R i j,
    actual_partial_const_mul b _ x i (dq j),actual_partial_const_mul b _ x j (dq i)]
  ring

theorem actual_complex_chart_exterior_add_real_scale (p q : SpaceTimeModel→V4) (b : ℝ)
    (x : SpaceTimeModel) (dp : ∀ i,DifferentiableAt ℝ (fun y=>p y i) x)
    (dq : ∀ i,DifferentiableAt ℝ (fun y=>q y i) x) (i j : Ix) :
    dOne (dChartOne (fun y=>realToComplexSlot (fun a=>p y a+b*q y a)) x) i j=
      dOne (dChartOne (fun y=>realToComplexSlot (p y)) x) i j+
        (b:ℂ)*dOne (dChartOne (fun y=>realToComplexSlot (q y)) x) i j := by
  have h : ∀ a,DifferentiableAt ℝ (fun y=>p y a+b*q y a) x := 
    fun a=>(dp a).add ((differentiableAt_const b).mul (dq a))
  rw [actual_realEmb_exterior (fun y a=>p y a+b*q y a) x h,actual_realEmb_exterior p x dp,
    actual_realEmb_exterior q x dq,actual_chart_exterior_add_real_scale p q b x dp dq,
    Complex.ofReal_add,Complex.ofReal_mul]

theorem actual_parameterPrimitive_smooth_at
    (Ω : Set SpaceTimeModel) (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (W : CanonicalRotationPrimitive Ω U H) (s : ℝ) (i : Ix) :
    ContDiffOn ℝ ∞ (fun y=>W.parameter y s i) Ω :=
  (contDiffOn_const.mul (W.zeroSmooth i)).add (contDiffOn_const.mul (W.halfSmooth i))

theorem actual_primitive_fits_closed_basic_shift
    (Ω : Set SpaceTimeModel) (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (hΩ : IsOpen Ω) (W : CanonicalRotationPrimitive Ω U H) (s : ℝ)
    (v : SpaceTimeModel→V4)
    (vS : ∀ i,ContDiffOn ℝ ∞ (fun y=>v y i) Ω)
    (vStat : ∀ i,translationInvariantOn (eAxis 0) (fun y=>v y i) Ω)
    (vZero : ∀ y∈Ω,v y 0=0)
    (vClosed : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (v z)) y)=0) :
    ∃ M : CanonicalRotationPrimitive Ω U H,
      ∀ y u i,M.parameter y u i=W.parameter y u i+((1-u)/(1-s))*v y i := by
  let C : ℝ := (1-s)⁻¹
  let p : SpaceTimeModel→V4 := fun y i=>W.zero y i+C*v y i
  let q : SpaceTimeModel→V4 := fun y i=>W.half y i+(C/2)*v y i
  have shape (y : SpaceTimeModel) (u : ℝ) (i : Ix) :
      registeredPrimitive p q y u i=W.parameter y u i+((1-u)/(1-s))*v y i := by
    unfold p q CanonicalRotationPrimitive.parameter registeredPrimitive realThetaBlendZero realThetaBlendHalf C
    simp only [div_eq_mul_inv]
    ring
  have smoothP (i : Ix) : ContDiffOn ℝ ∞ (fun y=>p y i) Ω :=
    (W.zeroSmooth i).add (contDiffOn_const.mul (vS i))
  have smoothQ (i : Ix) : ContDiffOn ℝ ∞ (fun y=>q y i) Ω :=
    (W.halfSmooth i).add (contDiffOn_const.mul (vS i))
  refine ⟨⟨p,q,smoothP,smoothQ,?_,?_,?_⟩,shape⟩
  · intro u i a y hy hz
    change registeredPrimitive p q (y+a • eAxis 0) u i=registeredPrimitive p q y u i
    have old := W.stationary u i a y hy hz
    change W.parameter (y+a • eAxis 0) u i=W.parameter y u i at old
    have e : v (y+a • eAxis 0) i=v y i:=vStat i a y hy hz
    rw [shape,shape,old,e]
  · intro y hy u
    have N : W.parameter y u 0=1-(registeredAngleDenPoly U).eval y u := W.normal y hy u
    rw [shape,N,vZero y hy,mul_zero,add_zero]
  · intro y hy u
    have e : (fun z=>realToComplexSlot (registeredPrimitive p q z u))=
        (fun z=>realToComplexSlot (fun i=>W.parameter z u i+((1-u)/(1-s))*v z i)) := by
      funext z i
      change (registeredPrimitive p q z u i:ℂ)=((W.parameter z u i+((1-u)/(1-s))*v z i:ℝ):ℂ)
      rw [shape]
    rw [e]
    funext i j
    have C : dOne (dChartOne (fun z=>realToComplexSlot (W.parameter z u)) y)=
        registeredPrimitiveTheta U H u y := W.curl y hy u
    rw [actual_complex_chart_exterior_add_real_scale (fun z=>W.parameter z u) v ((1-u)/(1-s)) y
      (fun a=>(((actual_parameterPrimitive_smooth_at Ω U H W u a) y hy).contDiffAt
        (hΩ.mem_nhds hy)).differentiableAt (by simp))
      (fun a=>((vS a y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)),
      C,vClosed y hy]
    simp only [Pi.zero_apply,mul_zero,add_zero]

theorem actual_fit_prescribed_theta_primitive
    (Ω : Set SpaceTimeModel) (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (hΩ : IsOpen Ω) (hConv : Convex ℝ Ω)
    (W : CanonicalRotationPrimitive Ω U H) (s : ℝ) (hs : s≠1)
    (target : SpaceTimeModel→V4)
    (targetSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>target y i) Ω)
    (targetTime : ∀ y∈Ω,target y 0=1-(registeredAngleDenPoly U).eval y s)
    (targetCurl : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (target z)) y)=
      registeredPrimitiveTheta U H s y) :
    ∃ M : CanonicalRotationPrimitive Ω U H, (fun y=>M.parameter y s)=target := by
  let v : SpaceTimeModel→V4 := fun y i=>target y i-W.parameter y s i
  have vS (i : Ix) : ContDiffOn ℝ ∞ (fun y=>v y i) Ω :=
    (targetSmooth i).sub (actual_parameterPrimitive_smooth_at Ω U H W s i)
  have v0 (y : SpaceTimeModel) (hy : y∈Ω) : v y 0=0 := by
    have N : W.parameter y s 0=1-(registeredAngleDenPoly U).eval y s := W.normal y hy s
    unfold v
    rw [targetTime y hy,N,sub_self]
  have d₁ (y : SpaceTimeModel) (hy : y∈Ω) (i : Ix) : DifferentiableAt ℝ (fun z=>target z i) y :=
    ((targetSmooth i y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have d₂ (y : SpaceTimeModel) (hy : y∈Ω) (i : Ix) : DifferentiableAt ℝ (fun z=>W.parameter z s i) y :=
    (((actual_parameterPrimitive_smooth_at Ω U H W s i) y hy).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have vD (y : SpaceTimeModel) (hy : y∈Ω) (i : Ix) : DifferentiableAt ℝ (fun z=>v z i) y :=
    (d₁ y hy i).sub (d₂ y hy i)
  have vC (y : SpaceTimeModel) (hy : y∈Ω) :
      dOne (dChartOne (fun z=>realToComplexSlot (v z)) y)=0 := by
    have eq : (fun z=>realToComplexSlot (v z))=
      (fun z=>realToComplexSlot (fun i=>target z i+(-1:ℝ)*W.parameter z s i)) := by
      funext z i
      change ((target z i-W.parameter z s i:ℝ):ℂ)=((target z i+(-1:ℝ)*W.parameter z s i:ℝ):ℂ)
      congr 1
      ring
    rw [eq]
    funext i j
    have C : dOne (dChartOne (fun z=>realToComplexSlot (W.parameter z s)) y)=
        registeredPrimitiveTheta U H s y := W.curl y hy s
    rw [actual_complex_chart_exterior_add_real_scale target (fun z=>W.parameter z s) (-1) y
      (d₁ y hy) (d₂ y hy),targetCurl y hy,C]
    simp
  have vStat (i : Ix) : translationInvariantOn (eAxis 0) (fun y=>v y i) Ω := by
    apply actual_zero_time_derivative_translation Ω hConv _ (fun y hy=>vD y hy i)
    intro y hy
    have ev : ∀ᶠ z in 𝓝 y,z∈Ω := hΩ.mem_nhds hy
    have V0 : (fun z=>v z 0)=ᶠ[𝓝 y] (fun _=>0) := ev.mono v0
    have e := congrArg (fun P : Two=>P 0 i) (vC y hy)
    rw [actual_realEmb_exterior v y (vD y hy)] at e
    have l : realExteriorChart v y 0 i=0 := Complex.ofReal_injective e
    unfold realExteriorChart chartPartial at l
    rw [V0.fderiv_eq] at l
    simpa using l
  obtain ⟨M,shape⟩ := actual_primitive_fits_closed_basic_shift Ω U H hΩ W s v vS vStat v0 vC
  refine ⟨M,?_⟩
  funext y i
  rw [shape,div_self (sub_ne_zero.mpr (Ne.symm hs))]
  unfold v
  ring

#print axioms actual_complex_chart_exterior_add_real_scale
#print axioms actual_primitive_fits_closed_basic_shift
#print axioms actual_fit_prescribed_theta_primitive
end
end EMClassification.Tod3.StationaryTransform

