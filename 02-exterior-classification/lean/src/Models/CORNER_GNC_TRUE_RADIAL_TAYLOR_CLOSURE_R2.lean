import TOD2_CORNER_GNC_ACTUAL_FARADAY_CLOSURE_ROWS
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The Taylor coefficient convention in C30R is ordinary
coefficient (not raw derivative). Each true outward coordinate
derivative therefore contributes m+1 at the next order. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology ContDiff
open EMClassification.Tod3.StationaryTransform
noncomputable section
set_option autoImplicit false

def gncRadialAffine (x:SpaceTimeModel) (r:ℝ) : SpaceTimeModel :=
  x+r • eAxis (1:Ix)

def gncOriginalRadialCoefficient (m:ℕ) (f:SpaceTimeModel→ℂ) (x:SpaceTimeModel) : ℂ :=
  iteratedDeriv m (fun r=>f (gncRadialAffine x r)) 0/(m.factorial:ℂ)

theorem gnc_actual_radial_affine_derivative (x:SpaceTimeModel) (r:ℝ) :
    HasDerivAt (gncRadialAffine x) (eAxis (1:Ix)) r := by
  let L : ℝ→L[ℝ]SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (eAxis (1:Ix))
  have H : HasFDerivAt (gncRadialAffine x) L r := L.hasFDerivAt.const_add x
  simpa only [L,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using H.hasDerivAt

theorem gnc_actual_radial_slot_is_derivative
    (f:SpaceTimeModel→ℂ) (x:SpaceTimeModel) (r:ℝ)
    (h:DifferentiableAt ℝ f (gncRadialAffine x r)) :
    dSlot f (gncRadialAffine x r) 1=deriv (fun u=>f (gncRadialAffine x u)) r := by
  have H := (h.hasFDerivAt.comp r (gnc_actual_radial_affine_derivative x r).hasFDerivAt).hasDerivAt
  have I := H.deriv
  change deriv (fun u=>f (gncRadialAffine x u)) r=(fderiv ℝ f (gncRadialAffine x r))
    ((ContinuousLinearMap.toSpanSingleton ℝ (eAxis (1:Ix))) 1) at I
  simpa only [dSlot,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using I.symm

theorem gnc_actual_Taylor_radial_lifts_one_word
    (f:SpaceTimeModel→ℂ) (x:SpaceTimeModel) (m:ℕ)
    (h:∀ᶠ r in 𝓝 (0:ℝ),DifferentiableAt ℝ f (gncRadialAffine x r)) :
    gncOriginalRadialCoefficient m (fun z=>dSlot f z 1) x =
      ((m+1:ℕ):ℂ)*gncOriginalRadialCoefficient (m+1) f x := by
  have G : (fun r=>dSlot f (gncRadialAffine x r) 1)=ᶠ[𝓝 (0:ℝ)]
      deriv (fun r=>f (gncRadialAffine x r)) :=
    h.mono fun r hr=>gnc_actual_radial_slot_is_derivative f x r hr
  unfold gncOriginalRadialCoefficient
  rw [G.iteratedDeriv_eq m,←iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  have Q : ((m.factorial:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have N : ((m+1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [Q,N]

theorem gnc_actual_Maxwell_closure_radial_Taylor_X
    (F:SpaceTimeModel→Two) (x:SpaceTimeModel) (m:ℕ) (a:Ix)
    (D:∀ᶠ r in 𝓝 (0:ℝ),DifferentiableAt ℝ (fun z=>F z 0 a) (gncRadialAffine x r))
    (C:∀ᶠ r in 𝓝 (0:ℝ),
      let z := gncRadialAffine x r
      (∀ᶠ y in 𝓝 z,skew (F y)) ∧
      (∀ i j,DifferentiableAt ℝ (fun w=>F w i j) z) ∧ dTwo (dChartTwo F z)=0)
    (P:ContDiffAt ℝ m (fun r=>dSlot (fun z=>F z 1 a) (gncRadialAffine x r) 0) 0)
    (Q:ContDiffAt ℝ m (fun r=>dSlot (fun z=>F z 0 1) (gncRadialAffine x r) a) 0) :
    ((m+1:ℕ):ℂ)*gncOriginalRadialCoefficient (m+1) (fun z=>F z 0 a) x=
      gncOriginalRadialCoefficient m (fun z=>dSlot (fun w=>F w 1 a) z 0) x+
      gncOriginalRadialCoefficient m (fun z=>dSlot (fun w=>F w 0 1) z a) x := by
  rw [←gnc_actual_Taylor_radial_lifts_one_word _ _ _ D]
  have G : (fun r=>dSlot (fun z=>F z 0 a) (gncRadialAffine x r) 1)=ᶠ[𝓝 (0:ℝ)]
      (fun r=>dSlot (fun z=>F z 1 a) (gncRadialAffine x r) 0+
        dSlot (fun z=>F z 0 1) (gncRadialAffine x r) a) :=
    C.mono fun r h=>gnc_original_closed_Faraday_radial_X F _ h.1 h.2.1 h.2.2 a
  unfold gncOriginalRadialCoefficient
  rw [G.iteratedDeriv_eq m]
  change iteratedDeriv m ((fun r=>dSlot (fun z=>F z 1 a) (gncRadialAffine x r) 0)+
      (fun r=>dSlot (fun z=>F z 0 1) (gncRadialAffine x r) a)) 0/_=_
  rw [iteratedDeriv_add P Q,add_div]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_affine_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_slot_is_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_Taylor_radial_lifts_one_word
#print axioms EMClassification.WedgeEdge.gnc_actual_Maxwell_closure_radial_Taylor_X
