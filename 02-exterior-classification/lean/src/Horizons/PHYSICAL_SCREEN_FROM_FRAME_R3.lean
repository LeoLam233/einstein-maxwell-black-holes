import TOD6_HORIZON_SPATIAL_SCREEN_FRAME_R2
import TOD6_HORIZON_LORENTZ_FRAME_SQUARE_R2

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The two source screen axes exist in the same physical Lorentz
frame as the boost plane. Their true pairings, not Euclidean
proxies, are read through the frame expansion. -/
theorem horizon_physical_screen_from_frame
    (hDim : Module.finrank ℝ E = 4)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hSym : ∀ x y, B x y = B y x)
    (q : Fin 4 → E)
    (hQ : ∀ i j, B (q i) (q j) = if i=j then horizonLorentzFrameSign i else 0)
    (m : E) (hm : B m m = 1) (hT : B (q 0) m = 0) :
    ∃ u v : E,
      B (q 0) u = 0 ∧ B (q 0) v = 0 ∧ B m u = 0 ∧ B m v = 0 ∧
        B u u = 1 ∧ B v v = 1 ∧ B u v = 0 := by
  let w : Fin 3 → ℝ := fun i => B (q i.succ) m
  have hW : horizonScreenDot w w = 1 := by
    have h := horizon_lorentz_frame_square_read hDim B q hQ m
    rw [hT,hm] at h
    simpa only [horizonScreenDot,w,pow_two,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_add] using h.symm
  obtain ⟨u,v,hu,hv,huu,hvv,huv⟩ := horizon_spatial_screen_frame w hW
  let R := fun r : Fin 3 → ℝ => ∑ i, r i • q i.succ
  have hRT (r : Fin 3 → ℝ) : B (q 0) (R r) = 0 := by
    simp [R,map_sum,map_smul,hQ,(Fin.succ_ne_zero _).symm]
  have hRM (r : Fin 3 → ℝ) : B m (R r) = horizonScreenDot w r := by
    simp only [R,map_sum,map_smul,smul_eq_mul,horizonScreenDot,w]
    apply Finset.sum_congr rfl
    intro i _
    rw [hSym m, mul_comm]
  have hRR (r s : Fin 3 → ℝ) : B (R r) (R s) = horizonScreenDot r s := by
    have hRead (g : Fin 3 → ℝ) (i : Fin 3) : B (q i.succ) (R g) = g i := by
      simp only [R,map_sum,map_smul,smul_eq_mul,hQ,Fin.succ_inj,horizonLorentzFrameSign,
        Fin.succ_ne_zero,ite_false,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    change B (R r) (∑ i : Fin 3, s i • q i.succ) = ∑ i, r i * s i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,hSym (R r) (q i.succ),hRead r,mul_comm]
  exact ⟨R u,R v,hRT _,hRT _,(hRM _).trans hu,(hRM _).trans hv,
    (hRR _ _).trans huu,(hRR _ _).trans hvv,(hRR _ _).trans huv⟩

end
end EMClassification
#print axioms EMClassification.horizon_physical_screen_from_frame

