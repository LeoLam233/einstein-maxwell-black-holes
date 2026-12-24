import TOD6_HORIZON_PHYSICAL_SCREEN_FROM_FRAME_R3
import TOD6_HORIZON_NULL_PAIR_NORMALIZED
import TOD6_LORENTZ_INVERSE_BOOST_SCREEN_PARAM

open Set Function
namespace EMClassification
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise true two-frame boost. Source screen axes are produced
inside the original Lorentz frame; their images are the actual
target screen axes, and every parameter is transported exactly. -/
theorem horizon_pointwise_boost_two_screens
    (hDim : Module.finrank ℝ E = 4) (B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (hC : ∀ x y, C x y = C y x)
    (A : E ≃ₗ[ℝ] E) (hA : ∀ x y, C (A x) (A y) = B x y)
    (q : Fin 4 → E) (qT : E)
    (hq : ∀ i j, B (q i) (q j) = if i=j then horizonLorentzFrameSign i else 0)
    (hqt : C qT qT = -1)
    (hγ : 1 < -C qT (A (q 0))) :
    let γ := -C qT (A (q 0))
    let lam := γ + Real.sqrt (γ^2-1)
    ∃ m n u v : E,
      B (q 0) m = 0 ∧ C qT n = 0 ∧ B m m = 1 ∧ C n n = 1 ∧
      B (q 0) u = 0 ∧ B (q 0) v = 0 ∧ B m u = 0 ∧ B m v = 0 ∧
      B u u = 1 ∧ B v v = 1 ∧ B u v = 0 ∧
      C qT (A u) = 0 ∧ C qT (A v) = 0 ∧
      C n (A u) = 0 ∧ C n (A v) = 0 ∧
      C (A u) (A u) = 1 ∧ C (A v) (A v) = 1 ∧ C (A u) (A v) = 0 ∧
      ∀ k a b : ℝ, A.symm (k • (qT+n) + a • A u + b • A v) =
        (lam⁻¹*k) • (q 0+m) + a • u + b • v := by
  let e := q 0
  have he : B e e = -1 := by simpa [e,horizonLorentzFrameSign] using hq 0 0
  let γ := -C qT (A e)
  let σ := Real.sqrt (γ^2-1)
  have hγ' : 1 < γ := hγ
  have hp : 0 ≤ γ^2-1 := by nlinarith only [hγ',sq_nonneg (γ-1)]
  have hV : γ^2-σ^2 = 1 := by dsimp [σ]; rw [Real.sq_sqrt hp]; ring
  obtain ⟨m,n,hm,hn,hmm,hnn,hE,hM⟩ :=
    LorentzBoost.plane_of_isometry_between B C hB hC A hA e qT he hqt hγ
  obtain ⟨u,v,hu,hv,hmu,hmv,huu,hvv,huv⟩ :=
    horizon_physical_screen_from_frame hDim B hB q hq m hmm hm
  obtain ⟨_,_,hS⟩ := LorentzBoost.screen_of_boost_plane_between B C A hA e qT m n γ σ hV hE hM
  obtain ⟨huT,huN⟩ := (hS u).mp ⟨hu,hmu⟩
  obtain ⟨hvT,hvN⟩ := (hS v).mp ⟨hv,hmv⟩
  exact ⟨m,n,u,v,hm,hn,hmm,hnn,hu,hv,hmu,hmv,huu,hvv,huv,huT,hvT,huN,hvN,
    (hA u u).trans huu,(hA v v).trans hvv,(hA u v).trans huv,
    fun k a b => LorentzBoost.inverse_boost_screen_parameter B C A hA e qT m n γ σ hγ'.le
      (Real.sqrt_nonneg _) hV hE hM u v k a b⟩

end
end EMClassification
#print axioms EMClassification.horizon_pointwise_boost_two_screens

