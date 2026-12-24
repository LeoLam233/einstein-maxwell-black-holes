import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import PHYSICAL_GEOMETRY
import Mathlib.Tactic.Ring

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Group differentiation reads the actual generator at the actual translated
event. In particular no separate uniqueness theorem for stationary flow is
needed to prove nonvanishing from freeness. -/
theorem stationaryGenerator_pushforward (φ : StationaryFlow M) (T : (x : M) → TVec x)
    (hg : Generates φ T) (t : ℝ) (x : M)
    (hφ : MDifferentiableAt STModel STModel (φ.eval t) x) :
    mfderiv STModel STModel (φ.eval t) x (T x) = T (φ.eval t x) := by
  let c : ℝ → M := fun s => φ.eval s x
  have h0 : c 0 = x := φ.zero x
  obtain ⟨hs,hv⟩ := hg x
  have hdc : MDifferentiableAt RModel STModel c 0 :=
    hs.contMDiffAt.mdifferentiableAt (by simp)
  have hφ0 : MDifferentiableAt STModel STModel (φ.eval t) (c 0) := by
    rw [h0]
    exact hφ
  have hcompose : velocity (φ.eval t ∘ c) 0 =
      mfderiv STModel STModel (φ.eval t) (c 0) (velocity c 0) := by
    exact congrArg (fun L : TangentSpace RModel (0 : ℝ) →L[ℝ] TVec (φ.eval t (c 0)) =>
      L (show TangentSpace RModel (0 : ℝ) from (1 : ℝ))) (mfderiv_comp 0 hφ0 hdc)
  have hpath : φ.eval t ∘ c = fun s : ℝ => φ.eval s (φ.eval t x) := by
    funext s
    change φ.eval t (φ.eval s x) = φ.eval s (φ.eval t x)
    rw [← φ.add t s x, ← φ.add s t x, add_comm t s]
  obtain ⟨_,hw⟩ := hg (φ.eval t x)
  -- Keep the actual dependent endpoint; first transport as heterogeneous equality.
  have hvel_congr (c₁ c₂ : ℝ → M) (he : c₁ = c₂) : HEq (velocity c₁ 0) (velocity c₂ 0) := by
    subst c₂
    rfl
  have hpathvel : HEq (velocity (φ.eval t ∘ c) 0)
      (velocity (fun s : ℝ => φ.eval s (φ.eval t x)) 0) :=
    hvel_congr _ _ hpath
  have htarget : HEq (velocity (fun s : ℝ => φ.eval s (φ.eval t x)) 0)
      (T (φ.eval t x)) := by
    rw [hw 0, φ.zero (φ.eval t x)]
  have hsource : HEq (mfderiv STModel STModel (φ.eval t) (c 0) (velocity c 0))
      (mfderiv STModel STModel (φ.eval t) x (T x)) := by
    change HEq (mfderiv STModel STModel (φ.eval t) (φ.eval 0 x)
      (velocity (fun s : ℝ => φ.eval s x) 0)) _
    rw [hv 0, φ.zero x]
  exact eq_of_heq (hsource.symm.trans ((heq_of_eq hcompose).symm.trans (hpathvel.trans htarget)))

end EMClassification

#print axioms EMClassification.stationaryGenerator_pushforward
