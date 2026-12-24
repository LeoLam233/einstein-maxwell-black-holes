import GEODESIC_ACTUAL_NORMAL_WORLD_R4

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
namespace ActualNormalBox
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}
  {A : ActualChartIVP G O z} (B : ActualNormalBox A)

/-- Recover the *same points* of the causal trace as the original
exponential of a positive multiple of a single launch vector.
The fixed ray is read from the actual logarithm at a point of the
same local trace. -/
theorem fixed_ray_from_normalized_log
    (x : SpaceTimeModel) (hx : x ∈ ball z B.r)
    (c : ℝ → SpaceTimeModel) (I : Set ℝ)
    (hIn : MapsTo c I (ball z B.r))
    (L : SpaceTimeModel →L[ℝ] ℝ) {s : ℝ} (hs : s ∈ I)
    (hPos : ∀ t ∈ I, 0 < L (B.log x (c t)))
    (hEq : ∀ t ∈ I, (L (B.log x (c t)))⁻¹ • B.log x (c t) =
      (L (B.log x (c s)))⁻¹ • B.log x (c s)) :
    ∃ ρ : ℝ → ℝ, ρ s = 1 ∧ ∀ t ∈ I, 0 < ρ t ∧
      B.log x (c t) = ρ t • B.log x (c s) ∧
      c t = A.endpoint x (ρ t • B.log x (c s)) := by
  let q := fun t => L (B.log x (c t))
  let ρ := fun t => q t / q s
  refine ⟨ρ,div_self (hPos s hs).ne',?_⟩
  intro t ht
  have hQ : q t ≠ 0 := (hPos t ht).ne'
  have hV : B.log x (c t) = ρ t • B.log x (c s) := by
    have h := congrArg (fun w : SpaceTimeModel => q t • w) (hEq t ht)
    change q t • ((q t)⁻¹ • B.log x (c t)) =
      q t • ((q s)⁻¹ • B.log x (c s)) at h
    rw [smul_smul,smul_smul,mul_inv_cancel₀ hQ,one_smul] at h
    simpa only [ρ,div_eq_mul_inv] using h
  refine ⟨div_pos (hPos t ht) (hPos s hs),hV,?_⟩
  rw [← hV,B.endpoint_log hx (hIn ht)]

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualNormalBox.fixed_ray_from_normalized_log
