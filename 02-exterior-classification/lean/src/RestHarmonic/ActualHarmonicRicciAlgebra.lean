import EINSTEIN_MAXWELL

/-! The original harmonic-coordinate cancellation, at coframe
level only: the full Lorentz inverse contracts spatial and temporal
slots correctly. No assumption that the historical metric is flat.
The actual jet/Christoffel producer is kept separate. -/
namespace EMClassification.Tod3.RestHarmonic
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev RestMetricDD := Ix4→Ix4→Ix4→Ix4→ℝ

def restHarmonicContract (Q X : Ix4→Ix4→ℝ) : ℝ :=
  ∑ a : Ix4,∑ k : Ix4,Q a k*X a k

theorem restHarmonicContract_add (Q X Y : Ix4→Ix4→ℝ) :
    restHarmonicContract Q (fun a k=>X a k+Y a k)=
      restHarmonicContract Q X+restHarmonicContract Q Y := by
  unfold restHarmonicContract
  simp only [mul_add,Finset.sum_add_distrib]

theorem restHarmonicContract_sub (Q X Y : Ix4→Ix4→ℝ) :
    restHarmonicContract Q (fun a k=>X a k-Y a k)=
      restHarmonicContract Q X-restHarmonicContract Q Y := by
  unfold restHarmonicContract
  simp only [mul_sub,Finset.sum_sub_distrib]

theorem restHarmonicContract_scale (Q X : Ix4→Ix4→ℝ) (c : ℝ) :
    restHarmonicContract Q (fun a k=>c*X a k)=c*restHarmonicContract Q X := by
  unfold restHarmonicContract
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun k _=>?_))
  ring

theorem restHarmonicContract_flip (Q X : Ix4→Ix4→ℝ)
    (hQ : ∀ a k,Q a k=Q k a) :
    restHarmonicContract Q (fun a k=>X k a)=restHarmonicContract Q X := by
  unfold restHarmonicContract
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun k _=>by rw [hQ k a]))

def restLowerChristoffelDD (E : RestMetricDD) (d k i j : Ix4) : ℝ :=
  (1/2:ℝ)*(E d i k j+E d j k i-E d k i j)

def restHarmonicDerivative (Q : Ix4→Ix4→ℝ) (E : RestMetricDD) (d j : Ix4) : ℝ :=
  restHarmonicContract Q (fun a k=>restLowerChristoffelDD E d j a k)

def restRicciPrincipal (Q : Ix4→Ix4→ℝ) (E : RestMetricDD) (i j : Ix4) : ℝ :=
  restHarmonicContract Q (fun a k=>restLowerChristoffelDD E a k i j-restLowerChristoffelDD E j k i a)

theorem restHarmonicDerivative_expand_same_slots
    (Q : Ix4→Ix4→ℝ) (E : RestMetricDD) (d j : Ix4)
    (hQ : ∀ a k,Q a k=Q k a) :
    restHarmonicDerivative Q E d j=
      restHarmonicContract Q (fun a k=>E d a j k)-
        (1/2:ℝ)*restHarmonicContract Q (fun a k=>E d j a k) := by
  unfold restHarmonicDerivative restLowerChristoffelDD
  rw [restHarmonicContract_scale,restHarmonicContract_sub,restHarmonicContract_add,
    restHarmonicContract_flip Q (fun a k=>E d a j k) hQ]
  ring

theorem restRicci_principal_cancel_same_Lorentz_inverse
    (Q : Ix4→Ix4→ℝ) (E : RestMetricDD) (i j : Ix4)
    (hQ : ∀ a k,Q a k=Q k a)
    (hD : ∀ a b c d,E a b c d=E b a c d)
    (hG : ∀ a b c d,E a b c d=E a b d c) :
    restRicciPrincipal Q E i j=
      -(1/2:ℝ)*restHarmonicContract Q (fun a k=>E a k i j)+
        (1/2:ℝ)*(restHarmonicDerivative Q E i j+restHarmonicDerivative Q E j i) := by
  rw [restHarmonicDerivative_expand_same_slots _ _ _ _ hQ,
    restHarmonicDerivative_expand_same_slots _ _ _ _ hQ]
  unfold restRicciPrincipal restLowerChristoffelDD
  have H (a k : Ix4) : (1/2:ℝ)*(E a i k j+E a j k i-E a k i j)-
      (1/2:ℝ)*(E j i k a+E j a k i-E j k i a)=
      (1/2:ℝ)*(E i a j k+E j k i a-E a k i j-E j i k a) := by
    rw [hD a i,hG i a k j,hD a j]
    ring
  simp_rw [H]
  rw [restHarmonicContract_scale,restHarmonicContract_sub,restHarmonicContract_sub,
    restHarmonicContract_add,restHarmonicContract_flip Q (fun a k=>E j a i k) hQ,
    restHarmonicContract_flip Q (fun a k=>E j i a k) hQ]
  rw [show (fun a k=>E j i a k)=(fun a k=>E i j a k) from funext (fun a=>funext (fun k=>hD j i a k))]
  ring

#print axioms restHarmonicContract_flip
#print axioms restRicci_principal_cancel_same_Lorentz_inverse
end
end EMClassification.Tod3.RestHarmonic
