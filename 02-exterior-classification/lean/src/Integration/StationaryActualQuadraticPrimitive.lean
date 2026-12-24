import integration_tod3.StationaryPrimitiveParameter
import integration_tod3.StationaryActualRegisteredAngleB

/-! The canonical local quadratic primitive. Only two actual
Poincaré solves are used; the family vanishes identically at s=1
and has the true curl and time normalization at every real s,
including parameter values at which the rational metric is not used. -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci
open scoped ContDiff Topology
noncomputable section

def realThetaBlendZero (s : ℝ) : ℝ := (s-1)*(2*s-1)
def realThetaBlendHalf (s : ℝ) : ℝ := -4*s*(s-1)

def registeredPrimitive (w₀ wh : SpaceTimeModel→V4) (x : SpaceTimeModel) (s : ℝ) : V4 :=
  fun i=>realThetaBlendZero s*w₀ x i+realThetaBlendHalf s*wh x i

def registeredPrimitiveChi (U : SpaceTimeModel→ℂ) (s : ℝ) (x : SpaceTimeModel) : ℂ :=
  denominator (U x) (s:ℂ)

def registeredPrimitiveTheta (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (s : ℝ) (x : SpaceTimeModel) : Two :=
  thetaForm (registeredPrimitiveChi U s) (fun y=>star (registeredPrimitiveChi U s y))
    (fun y=>scaleForm (((s:ℂ)-1)/2) (H y)) (fun y a b=>star (((s:ℂ)-1)/2*H y a b)) x

theorem actual_realBlend_coefficients (s : ℝ) :
    (realThetaBlendZero s:ℂ)=thetaBlendZero (s:ℂ) ∧
      (realThetaBlendHalf s:ℂ)=thetaBlendHalf (s:ℂ) := by
  constructor <;> simp [realThetaBlendZero,realThetaBlendHalf,thetaBlendZero,thetaBlendHalf]

theorem actual_realBlend_as_complex (w₀ wh : SpaceTimeModel→V4) (s : ℝ) :
    (fun x=>realToComplexSlot (registeredPrimitive w₀ wh x s)) =
      blendPrimitive (s:ℂ) (fun x=>realToComplexSlot (w₀ x)) (fun x=>realToComplexSlot (wh x)) := by
  funext x i
  change ((realThetaBlendZero s*w₀ x i+realThetaBlendHalf s*wh x i:ℝ):ℂ)=_
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,
    (actual_realBlend_coefficients s).1,(actual_realBlend_coefficients s).2]
  rfl

theorem actual_registered_primitiveTheta_entry (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (s : ℝ) (x : SpaceTimeModel) (i j : Ix) :
    registeredPrimitiveTheta U H s x i j=
      algebraThetaEntry (U x) (1-U x) (star (U x)) (1-star (U x)) (H x i j) (star (H x i j)) (s:ℂ) := by
  unfold registeredPrimitiveTheta thetaForm registeredPrimitiveChi denominator scaleForm algebraThetaEntry
  simp [star_add,star_mul,mul_comm,mul_assoc]

theorem actual_registered_primitiveDen_entry (U : SpaceTimeModel→ℂ) (s : ℝ) (x : SpaceTimeModel) :
    (Complex.normSq (registeredPrimitiveChi U s x):ℂ)=
      algebraD (U x) (1-U x) (star (U x)) (1-star (U x)) (s:ℂ) := by
  rw [actual_normSq_real_denominator]
  unfold registeredPrimitiveChi denominator algebraD
  simp [star_add,star_mul,mul_comm]

theorem actual_registered_primitive_zero (w₀ wh : SpaceTimeModel→V4) (x : SpaceTimeModel) :
    registeredPrimitive w₀ wh x 1=0 := by
  funext i
  simp [registeredPrimitive,realThetaBlendZero,realThetaBlendHalf]

theorem actual_registered_primitive_time_slot
    (U : SpaceTimeModel→ℂ) (w₀ wh : SpaceTimeModel→V4) (s : ℝ) (x : SpaceTimeModel)
    (h₀ : w₀ x 0=1-Complex.normSq (registeredPrimitiveChi U 0 x))
    (hh : wh x 0=1-Complex.normSq (registeredPrimitiveChi U (1/2) x)) :
    registeredPrimitive w₀ wh x s 0=1-Complex.normSq (registeredPrimitiveChi U s x) := by
  apply Complex.ofReal_injective
  simp only [registeredPrimitive,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  rw [(actual_realBlend_coefficients s).1,(actual_realBlend_coefficients s).2,h₀,hh]
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  rw [actual_registered_primitiveDen_entry,actual_registered_primitiveDen_entry,actual_registered_primitiveDen_entry]
  have e := stationary_actualD_blend (U x) (1-U x) (star (U x)) (1-star (U x)) (s:ℂ)
    (by ring) (by ring)
  simpa using e.symm

theorem actual_registered_primitive_curl
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (w₀ wh : SpaceTimeModel→V4)
    (s : ℝ) (x : SpaceTimeModel)
    (reg₀ : ∀ i,DifferentiableAt ℝ (fun y=>w₀ y i) x)
    (regh : ∀ i,DifferentiableAt ℝ (fun y=>wh y i) x)
    (h₀ : dOne (dChartOne (fun y=>realToComplexSlot (w₀ y)) x)=registeredPrimitiveTheta U H 0 x)
    (hh : dOne (dChartOne (fun y=>realToComplexSlot (wh y)) x)=registeredPrimitiveTheta U H (1/2) x) :
    dOne (dChartOne (fun y=>realToComplexSlot (registeredPrimitive w₀ wh y s)) x)=
      registeredPrimitiveTheta U H s x := by
  rw [actual_realBlend_as_complex]
  funext i j
  have R₀ : ∀ a,DifferentiableAt ℝ (fun y=>realToComplexSlot (w₀ y) a) x :=
    fun a=>Complex.ofRealCLM.differentiableAt.comp x (reg₀ a)
  have Rh : ∀ a,DifferentiableAt ℝ (fun y=>realToComplexSlot (wh y) a) x :=
    fun a=>Complex.ofRealCLM.differentiableAt.comp x (regh a)
  rw [actual_blend_primitive_slots (s:ℂ) _ _ x R₀ Rh,
    h₀,hh,actual_registered_primitiveTheta_entry,actual_registered_primitiveTheta_entry,
    actual_registered_primitiveTheta_entry]
  have e := stationary_actualTheta_blend (U x) (1-U x) (star (U x)) (1-star (U x))
    (H x i j) (star (H x i j)) (s:ℂ)
  simpa using e.symm

theorem actual_registered_primitive_joint_reg
    (w₀ wh : SpaceTimeModel→V4) (p : ℝ×SpaceTimeModel) (n : ℕ∞ω)
    (i : Ix) (h₀ : ContDiffAt ℝ n (fun y=>w₀ y i) p.2)
    (hh : ContDiffAt ℝ n (fun y=>wh y i) p.2) :
    ContDiffAt ℝ n (fun q : ℝ×SpaceTimeModel=>registeredPrimitive w₀ wh q.2 (Real.cos q.1) i) p := by
  have s : ContDiffAt ℝ n (fun q : ℝ×SpaceTimeModel=>Real.cos q.1) p :=
    Real.contDiff_cos.contDiffAt.comp p contDiff_fst.contDiffAt
  have g₀ : ContDiffAt ℝ n (fun q : ℝ×SpaceTimeModel=>w₀ q.2 i) p :=
    h₀.comp p contDiff_snd.contDiffAt
  have gh : ContDiffAt ℝ n (fun q : ℝ×SpaceTimeModel=>wh q.2 i) p :=
    hh.comp p contDiff_snd.contDiffAt
  unfold registeredPrimitive realThetaBlendZero realThetaBlendHalf
  exact ((((s.sub contDiffAt_const).mul ((contDiffAt_const.mul s).sub contDiffAt_const)).mul g₀)).add
    (((contDiffAt_const.mul s).mul (s.sub contDiffAt_const)).mul gh)

theorem actual_registered_primitive_invariant (w₀ wh : SpaceTimeModel→V4)
    (Ω : Set SpaceTimeModel) (s : ℝ) (i : Ix)
    (h₀ : translationInvariantOn (eAxis 0) (fun y=>w₀ y i) Ω)
    (hh : translationInvariantOn (eAxis 0) (fun y=>wh y i) Ω) :
    translationInvariantOn (eAxis 0) (fun y=>registeredPrimitive w₀ wh y s i) Ω := by
  intro r x hx hy
  simp only [registeredPrimitive,h₀ r x hx hy,hh r x hx hy]

#print axioms actual_registered_primitive_zero
#print axioms actual_registered_primitive_time_slot
#print axioms actual_registered_primitive_curl
#print axioms actual_registered_primitive_joint_reg
#print axioms actual_registered_primitive_invariant
end
end EMClassification.Tod3.StationaryTransform

