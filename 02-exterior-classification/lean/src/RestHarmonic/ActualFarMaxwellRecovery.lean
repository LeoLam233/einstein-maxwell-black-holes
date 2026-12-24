import integration_tod3.RestActualMaxwellFarHodgeSlots

/-! A bounded inverse of the original Maxwell contraction map
in the actual near-flat chart. The error is absorbed on all
six real two-form slots of the same F; orientation is exactly
one of the two signed physical stars, for the same signed pair. -/
namespace EMClassification.Tod3.RestHarmonic
open Filter Set Tod4
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_actual_far_Maxwell_two_contractions_control_same_field
    (g F : Cov2) (x : SpaceTimeModel) (s K ε D α β : ℝ)
    (hs : s=1 ∨ s= -1) (hdet : (g x).det<0)
    (K0 : 0≤K) (ε0 : 0≤ε) (D0 : 0≤D) (α0 : 0≤α) (β0 : 0≤β)
    (hD : (Real.sqrt (-(g x).det))⁻¹≤D)
    (hQ : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (hε : ∀ a b,|restWrittenMetricInv g x a b-originalRestFlatMetric a b|≤ε)
    (hsmall : 32*ε*(K+1)≤1)
    (hSk : ∀ i j,F x i j= -F x j i)
    (hE : ∀ i : Ix3,|F x 0 i.succ|≤α)
    (hB : ∀ i : Ix3,|s*hodgeTwo g F x 0 i.succ|≤β) :
    ∀ i j,|F x i j|≤32*(α+D*β) := by
  let ρ := Real.sqrt (-(g x).det)
  let R := raiseTwo g F x
  let L := restMaxwellAllSlotSize (F x)
  let E := ε*(K+1)
  let M := α+D*β+E*L
  have ρ0 : 0<ρ := Real.sqrt_pos.2 (neg_pos.mpr hdet)
  have L0 : 0≤L := Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>abs_nonneg _))
  have E0 : 0≤E := by unfold E; positivity
  have M0 : 0≤M := by unfold M; positivity
  have σ : |s|=1 := by rcases hs with J | J <;> rw [J] <;> norm_num
  rcases rest_actual_Hodge_cyclic_time_slots g F x hSk with ⟨H1,H2,H3⟩
  have reader (a b : Ix4) (i : Ix3) (H : hodgeTwo g F x 0 i.succ=ρ*R a b) :
      |R a b|≤D*β := by
    have G := hB i
    rw [H,abs_mul,σ,one_mul,abs_mul,abs_of_pos ρ0] at G
    have G' : |R a b|≤ρ⁻¹*β := by
      rw [mul_comm ρ⁻¹ β,←div_eq_mul_inv]
      exact (le_div_iff₀ ρ0).2 (by simpa only [mul_comm] using G)
    exact G'.trans (mul_le_mul_of_nonneg_right hD β0)
  have R1 : |R 2 3|≤D*β := reader 2 3 0 H1
  have R2 : |R 3 1|≤D*β := reader 3 1 1 H2
  have R3 : |R 1 2|≤D*β := reader 1 2 2 H3
  have readF (a b : Ix3) (H : |R a.succ b.succ|≤D*β) :
      |F x a.succ b.succ|≤M := by
    have J := rest_actual_Maxwell_raised_minus_flat_price g F x K ε hQ hε a.succ b.succ
    rw [rest_flat_raised_spatial_same_slot] at J
    change |R a.succ b.succ-F x a.succ b.succ|≤E*L at J
    calc
      _=|F x a.succ b.succ-R a.succ b.succ+R a.succ b.succ| := by rw [sub_add_cancel]
      _≤|F x a.succ b.succ-R a.succ b.succ|+|R a.succ b.succ| := abs_add_le ..
      _≤E*L+D*β := by rw [abs_sub_comm]; exact add_le_add J H
      _≤M := by unfold M; linarith only [α0]
  have F1 : |F x 2 3|≤M := readF 1 2 R1
  have F2 : |F x 3 1|≤M := readF 2 0 R2
  have F3 : |F x 1 2|≤M := readF 0 1 R3
  have electric (i : Ix3) : |F x 0 i.succ|≤M := (hE i).trans (by
    unfold M
    linarith only [mul_nonneg D0 β0,mul_nonneg E0 L0])
  have every (i j : Ix4) : |F x i j|≤M := by
    have q := congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i j) (orthoEM2_general_skew (F x) hSk)
    rw [q]
    fin_cases i <;> fin_cases j <;> simp [orthoEM2]
    all_goals
      first
      | exact M0
      | exact electric 0
      | exact electric 1
      | exact electric 2
      | exact F1
      | exact F2
      | exact F3
  have sum : L≤16*M := by
    unfold L restMaxwellAllSlotSize
    refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>every i j))).trans_eq ?_
    norm_num [Finset.card_univ,Finset.sum_const,nsmul_eq_mul]
    ring
  have small : 16*E*L≤L/2 := by
    have J := mul_le_mul_of_nonneg_right hsmall L0
    unfold E
    nlinarith only [J]
  have bound : L≤32*(α+D*β) := by
    unfold M at sum
    linarith only [sum,small]
  have each (i j : Ix4) : |F x i j|≤L := by
    unfold L restMaxwellAllSlotSize
    exact (Finset.single_le_sum
      (fun b _=>abs_nonneg (F x i b)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>abs_nonneg (F x a b))) (Finset.mem_univ i))
  exact fun i j=>(each i j).trans bound

theorem rest_actual_far_Maxwell_from_same_two_physical_potentials
    (g F : Cov2) (x : SpaceTimeModel) (u v : SpaceTimeModel→ℝ)
    (s K ε D α β : ℝ)
    (hs : s=1 ∨ s= -1) (hdet : (g x).det<0)
    (K0 : 0≤K) (ε0 : 0≤ε) (D0 : 0≤D) (α0 : 0≤α) (β0 : 0≤β)
    (hD : (Real.sqrt (-(g x).det))⁻¹≤D)
    (hQ : ∀ a b,|restWrittenMetricInv g x a b|≤K)
    (hε : ∀ a b,|restWrittenMetricInv g x a b-originalRestFlatMetric a b|≤ε)
    (hsmall : 32*ε*(K+1)≤1)
    (hSk : ∀ i j,F x i j= -F x j i)
    (dU : ∀ i : Ix3,chartPartial u x i.succ=F x 0 i.succ)
    (dV : ∀ i : Ix3,chartPartial v x i.succ=s*hodgeTwo g F x 0 i.succ)
    (hU : ∀ i : Ix3,|chartPartial u x i.succ|≤α)
    (hV : ∀ i : Ix3,|chartPartial v x i.succ|≤β) :
    ∀ i j,|F x i j|≤32*(α+D*β) :=
  rest_actual_far_Maxwell_two_contractions_control_same_field g F x s K ε D α β hs hdet
    K0 ε0 D0 α0 β0 hD hQ hε hsmall hSk (fun i=>dU i▸hU i) (fun i=>dV i▸hV i)

#print axioms rest_actual_far_Maxwell_two_contractions_control_same_field
#print axioms rest_actual_far_Maxwell_from_same_two_physical_potentials
end
end EMClassification.Tod3.RestHarmonic
