import integration_tod3.RestActualFiniteAnnularInterior

/-! Smooth coefficient functions of the physical jets give fixed
normalized-ball constants at every finite augmentation depth. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev RestFiniteCoefficientSlot (I : Type*) :=
  Sum (Ix3×Ix3) (I×RestFiniteJet I×RestFiniteJet I)

def restFiniteCoefficientFamily {I : Type*}
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ)
    (C : (I→ℝ)→I→RestFiniteJet I→RestFiniteJet I→ℝ)
    (j : RestFiniteCoefficientSlot I) (v : I→ℝ) : ℝ :=
  j.elim (fun a=>A v a.1 a.2) (fun i=>C v i.1 i.2.1 i.2.2)

theorem rest_actual_finite_local_coefficient_budget
    {I : Type*} [Fintype I] (Ω : Set (I→ℝ)) (hΩ : IsOpen Ω) (h0 : (0 : I→ℝ)∈Ω)
    (A : (I→ℝ)→Matrix Ix3 Ix3 ℝ)
    (C : (I→ℝ)→I→RestFiniteJet I→RestFiniteJet I→ℝ)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun v=>A v i j) Ω)
    (hC : ∀ k p q,ContDiffOn ℝ ∞ (fun v=>C v k p q) Ω)
    (flat : ∀ i j,A 0 i j=(if i=j then 1 else 0)) :
    ∃ δ>0,∃ K≥1,closedBall (0 : I→ℝ) δ⊆Ω∧RestFiniteLocalCoefficientBudget A C δ K := by
  classical
  have hs (j : RestFiniteCoefficientSlot I) : ContDiffOn ℝ ∞ (restFiniteCoefficientFamily A C j) Ω := by
    cases j with
    | inl ij => exact hA ij.1 ij.2
    | inr k => exact hC k.1 k.2.1 k.2.2
  obtain ⟨r,r0,K,K0,D,S,L⟩ := rest_actual_finite_smooth_coefficients_uniform
    Ω hΩ (restFiniteCoefficientFamily A C) hs 0 h0
  let B := K+1
  have B1 : 1≤B := by unfold B; linarith only [K0]
  have B0 : 0<B := zero_lt_one.trans_le B1
  let δ := min r (1/(18*B))
  have δ0 : 0<δ := lt_min r0 (by positivity)
  have sub : closedBall (0 : I→ℝ) δ⊆closedBall (0 : I→ℝ) r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hc : (0 : I→ℝ)∈closedBall (0 : I→ℝ) δ := mem_closedBall_self δ0.le
  have price (v : I→ℝ) (hv : v∈closedBall (0 : I→ℝ) δ) :
      K*‖v-(0 : I→ℝ)‖≤1/18 := by
    have d : ‖v-(0 : I→ℝ)‖≤δ := by simpa only [mem_closedBall,dist_eq_norm] using hv
    calc
      _≤B*‖v-(0 : I→ℝ)‖ := mul_le_mul_of_nonneg_right (by unfold B; linarith) (norm_nonneg _)
      _≤B*(1/(18*B)) := mul_le_mul_of_nonneg_left (d.trans (min_le_right _ _)) B0.le
      _=_ := by field_simp [B0.ne']
  refine ⟨δ,δ0,B,B1,sub.trans D,⟨?_,?_,?_,?_,?_⟩⟩
  · intro v hv y
    apply rest_actual_spatial_coercivity_from_entry_price
    intro a b
    have E := (L (Sum.inl (a,b)) v (sub hv) 0 (sub hc)).trans (price v hv)
    change |A v a b-A 0 a b|≤1/18 at E
    rwa [flat] at E
  · intro v hv a b
    exact (S (Sum.inl (a,b)) v (sub hv)).trans (by unfold B; linarith)
  · intro v hv w hw a b
    exact (L (Sum.inl (a,b)) v (sub hv) w (sub hw)).trans
      (mul_le_mul_of_nonneg_right (by unfold B; linarith) (norm_nonneg _))
  · intro v hv i p q
    exact (S (Sum.inr (i,p,q)) v (sub hv)).trans (by unfold B; linarith)
  · intro v hv w hw i p q
    exact (L (Sum.inr (i,p,q)) v (sub hv) w (sub hw)).trans
      (mul_le_mul_of_nonneg_right (by unfold B; linarith) (norm_nonneg _))

#print axioms rest_actual_finite_local_coefficient_budget
end
end EMClassification.Tod3.RestHarmonic
