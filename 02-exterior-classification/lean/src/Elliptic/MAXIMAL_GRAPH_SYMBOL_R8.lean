import CAUSAL
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! C30R eq:graph-symbol (L3674ff.). The flux is varied in the actual
timelike conormal cone, and the inverse-metric covectors are written
using their metric dual tangent vectors at the same point. -/
namespace EMClassification.Tod4
open scoped BigOperators Manifold
noncomputable section

/-- Conormal evaluation of the physical graph flux in one direction.
    The factor m is the positive coordinate volume density
    sqrt(-det g); c is b.η = -g⁻¹(α,η) and n is g⁻¹(η,η). -/
def graphFluxRay (m P c n s : ℝ) : ℝ :=
  m * (c + s*n) / Real.sqrt (P - (2*c)*s - n*s^2)

theorem graphFluxRay_hasDerivAt (m P c n : ℝ) (hP : 0 < P) :
    HasDerivAt (graphFluxRay m P c n)
      (m / Real.sqrt P * (n + c^2/P)) 0 := by
  let p : ℝ → ℝ := fun s => P - (2*c)*s - n*s^2
  let b : ℝ → ℝ := fun s => m * (c + s*n)
  have t : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id _
  have hu : HasDerivAt (fun s : ℝ => (2*c)*s) (2*c) 0 := by simpa using t.const_mul (2*c)
  have hv : HasDerivAt (fun s : ℝ => n*s^2) 0 0 := by simpa using (t.pow 2).const_mul n
  have hp : HasDerivAt p (-(2*c)) 0 := by
    have hp' : HasDerivAt (fun s : ℝ => P - (2*c)*s) (0 - 2*c) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0:ℝ) P) hu
    change HasDerivAt ((fun s : ℝ => P - (2*c)*s) - (fun s : ℝ => n*s^2)) (-(2*c)) 0
    have he : ((0 : ℝ) - 2*c) - 0 = -(2*c) := by ring
    exact he ▸ HasDerivAt.sub hp' hv
  have hb : HasDerivAt b (m*n) 0 := by
    have hb' : HasDerivAt (fun s : ℝ => c + s*n) n 0 := by
      simpa using (t.mul_const n).const_add c
    exact HasDerivAt.const_mul m hb'
  have hp0 : p 0 = P := by simp [p]
  have hz : Real.sqrt P ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hs : HasDerivAt (fun s => Real.sqrt (p s)) ((-c) / Real.sqrt P) 0 := by
    have h := (Real.hasDerivAt_sqrt (show p 0 ≠ 0 by rw [hp0]; exact hP.ne')).comp 0 hp
    change HasDerivAt (fun s => Real.sqrt (p s)) ((1 / (2 * Real.sqrt (p 0))) * -(2*c)) 0 at h
    rw [hp0] at h
    convert h using 1
    field_simp
  have hdiv := hb.div hs (show Real.sqrt (p 0) ≠ 0 by rwa [hp0])
  change HasDerivAt (fun s => b s / Real.sqrt (p s)) _ _
  convert hdiv using 1
  rw [hp0, show b 0 = m*c by simp [b]]
  generalize hR : Real.sqrt P = R
  have hRn : R ≠ 0 := by rwa [← hR]
  have hh : R ^ 2 = P := by rw [← hR]; exact Real.sq_sqrt hP.le
  rw [←hh]
  field_simp
  simp only [sub_neg_eq_add]

private def minkGraph (u v : SpaceTimeModel) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ

private theorem minkGraph_orth_pos {α η : SpaceTimeModel}
    (hα : minkGraph α α < 0) (horth : minkGraph η α = 0) (hη : η ≠ 0) :
    0 < minkGraph η η := by
  let A := ∑ i : Fin 3, (α i.succ)^2
  let N := ∑ i : Fin 3, (η i.succ)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have dA : A < (α 0)^2 := by
    unfold minkGraph at hα
    simpa [A, pow_two] using (show (∑ i : Fin 3, α i.succ * α i.succ) < α 0 * α 0 by
      linarith only [hα])
  have a0 : 0 < (α 0)^2 := hA.trans_lt dA
  have dot : (∑ i : Fin 3, η i.succ * α i.succ) = η 0 * α 0 := by
    unfold minkGraph at horth
    linarith only [horth]
  have cs : (η 0)^2*(α 0)^2 ≤ N*A := by
    have cs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => η i.succ) (fun i : Fin 3 => α i.succ)
    rw [dot, mul_pow] at cs'
    exact cs'
  have npos : 0 < N := by
    by_contra! hn
    have nz : N = 0 := le_antisymm hn hN
    have z : η 0 = 0 := by
      rw [nz, zero_mul] at cs
      by_contra ha
      exact (not_lt_of_ge cs) (mul_pos (sq_pos_of_ne_zero ha) a0)
    have normZ : ‖η‖^2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, z]
      change 0 ^ 2 + N = 0
      rw [nz]
      norm_num
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hη)) normZ
  have hn : (η 0)^2 < N := by
    by_contra! hh
    have hr : N * (α 0)^2 ≤ (η 0)^2 * (α 0)^2 :=
      mul_le_mul_of_nonneg_right hh a0.le
    exact (not_lt_of_ge hr) (cs.trans_lt (mul_lt_mul_of_pos_left dA npos))
  unfold minkGraph
  have ep : 0 < -(η 0)^2 + N := by linarith only [hn]
  simpa [N, pow_two] using ep

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem actualTimelikeOrthogonalPositive (g : MetricField M) (hg : LorentzSignature g)
    (x : M) (α η : TVec x) (hα : g x α α < 0) (ho : g x η α = 0) (hη : η ≠ 0) :
    0 < g x η η := by
  obtain ⟨L, hL⟩ := hg x
  have ha : minkGraph (L α) (L α) < 0 := by rw [hL] at hα; exact hα
  have he : minkGraph (L η) (L α) = 0 := by rw [hL] at ho; exact ho
  have hn : L η ≠ 0 := by
    intro h
    exact hη (L.injective (h.trans (map_zero L).symm))
  rw [hL]
  exact minkGraph_orth_pos ha he hn

/-- The positive symbol has no timelike-Killing assumption. The true
    conormal evaluates to one on T, whereas gradient variations along
    the graph evaluate to zero. -/
theorem actualMaximalGraph_symbolPositive (g : MetricField M) (hg : LorentzSignature g)
    (x : M) (T α η : TVec x) {P m : ℝ} (hP : 0 < P) (hm : 0 < m)
    (hα : g x α α = -P) (ht : g x α T = 1) (he : g x η T = 0) (hη : η ≠ 0) :
    0 < m / Real.sqrt P * (g x η η + (g x η α)^2/P) := by
  let c := g x η α / P
  let w := η + c • α
  have hw : w ≠ 0 := by
    intro h
    have hc := congrArg (fun z => g x z T) h
    have hz : c = 0 := by simpa [w, he, ht] using hc
    exact hη (by simpa [w, hz] using h)
  have how : g x w α = 0 := by
    change g x (η+c • α) α = 0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hα, c]
    field_simp [hP.ne']; ring
  have hsym : g x α η = g x η α := by
    obtain ⟨L, hL⟩ := hg x
    rw [hL, hL, mul_comm (L α 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hident : g x w w = g x η η + (g x η α)^2/P := by
    change g x (η+c • α) (η+c • α) = _
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hα, hsym, c]
    field_simp [hP.ne']; ring
  rw [← hident]
  exact mul_pos (div_pos hm (Real.sqrt_pos.2 hP))
    (actualTimelikeOrthogonalPositive g hg x α w (hα.symm ▸ neg_neg_of_pos hP) how hw)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphFluxRay_hasDerivAt
#print axioms EMClassification.Tod4.actualTimelikeOrthogonalPositive
#print axioms EMClassification.Tod4.actualMaximalGraph_symbolPositive
