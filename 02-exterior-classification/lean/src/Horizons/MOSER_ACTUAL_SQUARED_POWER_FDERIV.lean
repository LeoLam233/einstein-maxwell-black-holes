import TOD6_HORIZON_MOSER_POSPART_DERIV_R2

open Set Function
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact derivative of the rough C30R power test, with its honest
positive-part derivative and the squared smooth cutoff. -/
theorem horizon_moser_actual_squared_power_fderiv
    (η z : E → ℝ) (p : ℕ) {x : E}
    (hη : DifferentiableAt ℝ η x) (hz : ContinuousAt z x)
    (hP : DifferentiableAt ℝ (fun y => max 0 (z y)) x) :
    let W := fun y => 1+max 0 (z y)
    let dW := if 0 < z x then fderiv ℝ z x else 0
    fderiv ℝ (fun y => η y^2*W y^p) x =
      (2*η x*W x^p) • fderiv ℝ η x +
        ((p:ℝ)*η x^2*W x^(p-1)) • dW := by
  dsimp only
  let W := fun y => 1+max 0 (z y)
  let dW := if 0 < z x then fderiv ℝ z x else 0
  have hD : HasFDerivAt W dW x := by
    have h := hP.hasFDerivAt.const_add 1
    rw [horizon_moser_pospart_fderiv hz hP] at h
    exact h
  have ha : HasFDerivAt (fun y => η y^2) ((2*η x:ℝ) • fderiv ℝ η x) x := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one] using hη.hasFDerivAt.pow 2
  have hb : HasFDerivAt (fun y => W y^p) (((p:ℝ)*W x^(p-1)) • dW) x := by
    simpa only [nsmul_eq_mul] using hD.pow p
  have hp₀ := (ha.mul hb).fderiv
  change fderiv ℝ ((fun y => η y^2) * (fun y => W y^p)) x = _
  rw [hp₀,smul_smul,smul_smul,add_comm]
  congr 1 <;> congr 1 <;> ring

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_squared_power_fderiv