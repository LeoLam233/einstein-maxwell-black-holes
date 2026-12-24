import integration_tod3.RecoveryEndsCompactCore
import integration_tod3.RecoveryScalarBranches

/-! C30R round strip compactness from the true finite end exhaustions.
The radius used by the conformal development is exp ℓ=(p+N)/scale.
The original lapse tending to zero at every inner end, and to infinity
in the distinguished end, suffice; no compact strip is stipulated. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualRoundLapseScale (d : ℝ) : ℝ := if 0<d then d else 2

def actualRoundInnerRadius (d : ℝ) : ℝ := d/actualRoundLapseScale d

def actualRoundLapseRadius (d p N : ℝ) : ℝ := (p+N)/actualRoundLapseScale d

theorem actual_round_lapse_scale_positive (d : ℝ) : 0<actualRoundLapseScale d := by
  unfold actualRoundLapseScale
  split <;> positivity

theorem actual_round_inner_radius_cases (d : ℝ) (d0 : 0≤d) :
    (0<d → actualRoundInnerRadius d=1) ∧ (d=0 → actualRoundInnerRadius d=0) ∧
    0≤actualRoundInnerRadius d := by
  refine ⟨?_,?_,div_nonneg d0 (actual_round_lapse_scale_positive d).le⟩
  · intro h
    simp [actualRoundInnerRadius,actualRoundLapseScale,h,h.ne']
  · rintro rfl
    simp [actualRoundInnerRadius]

theorem actual_round_lapse_two_side_price (d p N : ℝ) (d0 : 0≤d)
    (p0 : 0<p) (n0 : 0<N) (inv : p^2-N^2=d^2) :
    actualRoundInnerRadius d<actualRoundLapseRadius d p N ∧
      actualRoundLapseRadius d p N-actualRoundInnerRadius d≤2*N/actualRoundLapseScale d ∧
      N/actualRoundLapseScale d<actualRoundLapseRadius d p N := by
  have pd : d≤p := by
    by_contra! h
    have Q := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos d0 p0)
    nlinarith only [Q,inv,sq_nonneg N]
  have pδ : p≤d+N := by
    by_contra! h
    have Q := mul_pos (sub_pos.mpr h) (by linarith only [p0,d0,n0] : 0<p+(d+N))
    nlinarith only [Q,inv,mul_nonneg d0 n0.le,sq_nonneg N]
  have s := actual_round_lapse_scale_positive d
  refine ⟨(div_lt_div_iff_of_pos_right s).mpr (by linarith only [pd,n0]),?_,
    (div_lt_div_iff_of_pos_right s).mpr (lt_add_of_pos_left N p0)⟩
  unfold actualRoundLapseRadius actualRoundInnerRadius
  rw [←sub_div]
  exact (div_le_div_iff_of_pos_right s).mpr (by linarith only [pδ])

theorem actual_round_exponential_level_reads_lapse_radius (d p N : ℝ)
    (p0 : 0<p) (n0 : 0<N) :
    Real.exp (Real.log (p+N)-Real.log (actualRoundLapseScale d))=
      actualRoundLapseRadius d p N := by
  rw [Real.exp_sub,Real.exp_log (add_pos p0 n0),Real.exp_log (actual_round_lapse_scale_positive d)]
  rfl

theorem actual_round_compact_strips_from_original_ends
    {M ι : Type*} [TopologicalSpace M] [Fintype ι]
    (d : ℝ) (d0 : 0≤d) (p N : M→ℝ) (pC : Continuous p) (NC : Continuous N)
    (p0 : ∀ x,0<p x) (n0 : ∀ x,0<N x) (inv : ∀ x,(p x)^2-(N x)^2=d^2)
    (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i,Antitone (T i)) (od : Antitone O)
    (core : ∀ n,IsCompact ((⋃ i,T i n)∪O n)ᶜ)
    (lim : ∀ i ε,0<ε→∃ n,∀ x∈T i n,N x<ε)
    (far : ∀ A : ℝ,∃ n,∀ x∈O n,A≤N x)
    (a b : ℝ) (a0 : actualRoundInnerRadius d<a) :
    IsCompact {x : M|actualRoundLapseRadius d (p x) (N x)∈Icc a b} := by
  let R := fun x : M=>actualRoundLapseRadius d (p x) (N x)
  let r₀ := actualRoundInnerRadius d
  let S := actualRoundLapseScale d
  have S0 : 0<S := actual_round_lapse_scale_positive d
  have rc : Continuous R := (pC.add NC).div_const _
  have RI (i : ι) (V : Set ℝ) (hV : V∈𝓝 r₀) : ∃ n,∀ x∈T i n,R x∈V := by
    obtain ⟨ε,ε0,B⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨n,hn⟩ := lim i (ε*S/2) (by positivity)
    refine ⟨n,fun x hx=>B ?_⟩
    obtain ⟨M,bd,_⟩ := actual_round_lapse_two_side_price d (p x) (N x) d0 (p0 x) (n0 x) (inv x)
    change r₀<R x at M
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr M)]
    refine bd.trans_lt ?_
    apply (div_lt_iff₀ S0).mpr
    have B := hn x hx
    change N x<ε*S/2 at B
    linarith only [B]
  have RF (K : Set ℝ) (cK : IsCompact K) : ∃ n,∀ x∈O n,R x∉K := by
    rcases K.eq_empty_or_nonempty with Z | K0
    · subst K
      exact ⟨0,fun _ _=>by simp⟩
    · obtain ⟨m,hm,mmax⟩ := cK.exists_isMaxOn (f:=id) K0 continuous_id.continuousOn
      obtain ⟨n,hn⟩ := far (m*S)
      refine ⟨n,fun x hx hK=>?_⟩
      have px := (actual_round_lapse_two_side_price d (p x) (N x) d0 (p0 x) (n0 x) (inv x)).2.2
      have b : m≤N x/S := (le_div_iff₀ S0).mpr (hn x hx)
      have q : R x≤m := mmax hK
      exact (lt_irrefl m) ((b.trans_lt px).trans_le q)
  exact compact_preimage_from_finite_end_limits R rc (fun _ : ι=>r₀) T O td od core RI RF
    isCompact_Icc (fun _ h=>not_lt_of_ge h.1 a0)

#print axioms actual_round_lapse_two_side_price
#print axioms actual_round_exponential_level_reads_lapse_radius
#print axioms actual_round_compact_strips_from_original_ends
end
end EMClassification.Tod3.Recovery