import integration_tod3.PairedFluxChartSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! C30R L4568–4595, L4634–4656, L4680–4697. Parameters and
the final coercive square come from the same physical chart rows;
the degenerate first-potential case is included by identity rotation. -/
namespace EMClassification.Tod3.PairedGeometry

open EMClassification.PairedFlux

noncomputable section

structure ActualPairSlot where
  a : ℝ
  j : ℝ
  p : ℝ
  n : ℝ
  m : ℝ
  W₀ : ℝ
  K₂ : ℝ
  E₁ : V3
  B₁ : V3
  magnetic : V3
  c : V3
  lapse_nonneg : 0 ≤ n
  lapse_compare : n ≤ m
  m_pos : 0 < m
  W_nonneg : 0 ≤ W₀
  K_nonneg : 0 ≤ K₂
  m_exact : m=p+1-(a^2+j^2)/2
  W_exact : W₀=1+n^2-p^2-(a^2+j^2)
  B_exact : magnetic=m • c-qRaw a j E₁ B₁

namespace ActualPairSlot

def u (S : ActualPairSlot) : ℝ := S.a^2+S.j^2
def ℓ (S : ActualPairSlot) : ℝ := S.u/2
def r (S : ActualPairSlot) : ℝ := Real.sqrt S.u
def δ (S : ActualPairSlot) : ℝ := (S.p+2)⁻¹
def ρ (S : ActualPairSlot) : ℝ := 1-S.δ
def σ (S : ActualPairSlot) : ℝ := S.n*S.δ
def α (S : ActualPairSlot) : ℝ := S.m*S.δ
def t (S : ActualPairSlot) : ℝ := (4/5)*S.σ

def C (S : ActualPairSlot) : V3 := (2*S.δ)⁻¹ • S.c
def P (S : ActualPairSlot) : V3 := (rotate S.a S.j S.E₁ S.B₁).1
def Q₀ (S : ActualPairSlot) : V3 :=
  (rotate S.a S.j S.E₁ S.B₁).2 + (S.r*S.δ) • S.C

def H (S : ActualPairSlot) (z : ℝ) : ℝ :=
  physicalH S.K₂ S.p S.n S.W₀ z S.E₁ S.B₁ S.magnetic (qRaw S.a S.j S.E₁ S.B₁) S.c

theorem u_nonneg (S : ActualPairSlot) : 0 ≤ S.u := by unfold u; positivity
theorem r_sq (S : ActualPairSlot) : S.r^2=S.u := Real.sq_sqrt S.u_nonneg

theorem denominator (S : ActualPairSlot) : 1 < S.p+2 := by
  have hm := S.m_pos
  have hu := S.u_nonneg
  have e : S.m = S.p+1-S.u/2 := S.m_exact
  linarith only [hm,hu,e]

theorem δ_pos (S : ActualPairSlot) : 0 < S.δ :=
  inv_pos.2 ((by norm_num : (0:ℝ)<1).trans S.denominator)

theorem δ_lt (S : ActualPairSlot) : S.δ<1 := by
  unfold δ
  exact inv_lt_one_of_one_lt₀ S.denominator

theorem scale_p (S : ActualPairSlot) : S.p*S.δ=1-2*S.δ := by
  unfold δ
  field_simp [show S.p+2 ≠ 0 from ne_of_gt ((by norm_num : (0:ℝ)<1).trans S.denominator)] ; ring

theorem rho_from_mass (S : ActualPairSlot) : S.ρ=(S.m+S.ℓ)*S.δ := by
  have e : S.m = S.p+1-S.ℓ := S.m_exact
  unfold ρ
  nlinarith only [S.scale_p,congrArg (fun x : ℝ => x*S.δ) e]

theorem alpha_fits (S : ActualPairSlot) : 0<S.α ∧ S.σ≤S.α ∧ S.α≤S.ρ := by
  have a : 0<S.α := mul_pos S.m_pos S.δ_pos
  have b : S.σ≤S.α := mul_le_mul_of_nonneg_right S.lapse_compare S.δ_pos.le
  have c : S.α≤S.ρ := by
    rw [S.rho_from_mass]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg S.u_nonneg (by norm_num))) S.δ_pos.le
  exact ⟨a,b,c⟩

theorem half_charge_small (S : ActualPairSlot) : 0 ≤ S.ℓ ∧ S.ℓ<1 := by
  have n : 0 ≤ S.ℓ := div_nonneg S.u_nonneg (by norm_num)
  refine ⟨n,?_⟩
  have e : S.W₀ = S.n^2-S.m^2+2*S.m*(1-S.ℓ)-S.ℓ^2 := by
    have p : S.p=S.m-1+S.ℓ := by
      have f : S.m=S.p+1-S.ℓ := S.m_exact
      linarith only [f]
    have w : S.W₀=1+S.n^2-S.p^2-2*S.ℓ := by rw [S.W_exact]; unfold ℓ u; ring
    rw [w,p]
    ring
  by_contra! h
  have nn := pow_le_pow_left₀ S.lapse_nonneg S.lapse_compare 2
  have mm := mul_nonpos_of_nonneg_of_nonpos S.m_pos.le (sub_nonpos.mpr h)
  exact (not_lt_of_ge S.W_nonneg) (by nlinarith only [e,nn,mm,sq_pos_of_pos (lt_of_lt_of_le (by norm_num) h)])

theorem W_exact_scaled (S : ActualPairSlot) :
    S.W₀*S.δ^2=W1 S.δ (S.σ^2)-S.u*S.δ^2 := by
  change S.W₀*S.δ^2=W1 S.δ ((S.n*S.δ)^2)-S.u*S.δ^2
  have w : S.W₀=1+S.n^2-S.p^2-S.u := S.W_exact
  rw [w]
  unfold W1
  nlinarith only [congrArg (fun x : ℝ => x^2) S.scale_p]

theorem same_fields_diagonal (S : ActualPairSlot) (z : ℝ) :
    S.H z =
      S.K₂/2+sq3 S.P+(1+S.r^2)*sq3 (S.Q₀-(S.r*Az S.σ z/(1+S.r^2)) • S.C)+
        (Dz S.r S.δ S.σ z/(1+S.r^2))*sq3 S.C := by
  rw [←source_diagonal_identity]
  unfold H
  have pc : 2*S.δ≠0 := (mul_pos (by norm_num) S.δ_pos).ne'
  have cc : S.c=(2*S.δ) • S.C := by
    unfold C
    rw [smul_smul,mul_inv_cancel₀ pc,one_smul]
  have qr : S.r • (rotate S.a S.j S.E₁ S.B₁).2 = qRaw S.a S.j S.E₁ S.B₁ :=
    (source_rotation S.a S.j S.E₁ S.B₁).2.2
  have rot : S.Q₀-(S.r*S.δ) • S.C=(rotate S.a S.j S.E₁ S.B₁).2 := by
    unfold Q₀
    exact add_sub_cancel_right _ _
  have e : qRaw S.a S.j S.E₁ S.B₁=S.r • S.Q₀-(S.r^2*S.δ) • S.C := by
    rw [←qr,Q₀,smul_add,smul_smul,show S.r*(S.r*S.δ)=S.r^2*S.δ by ring]
    exact (add_sub_cancel_right _ _).symm
  have em : S.magnetic=(2*(1-S.δ)) • S.C-S.r • S.Q₀ := by
    rw [S.B_exact,cc,e,smul_smul]
    have M : S.m*(2*S.δ)+S.r^2*S.δ=2*(1-S.δ) := by
      rw [S.r_sq]
      have R := S.rho_from_mass
      unfold ρ ℓ at R
      linarith only [R]
    calc
      _ = (S.m*(2*S.δ)+S.r^2*S.δ) • S.C-S.r • S.Q₀ := by rw [add_smul]; abel
      _ = _ := by rw [M]
  have hS : sq3 S.E₁+sq3 S.B₁=sq3 S.P+sq3 (S.Q₀-(S.r*S.δ) • S.C) := by
    rw [rot]
    exact (source_rotation S.a S.j S.E₁ S.B₁).1.symm
  exact normalized_is_original S.scale_p rfl (by simpa only [S.r_sq] using S.W_exact_scaled) hS em e cc

theorem same_fields_last_square_positive (S : ActualPairSlot) {z : ℝ}
    (ht : S.t≤z) (hz : z≤1) : 0 < Dz S.r S.δ S.σ z := by
  obtain ⟨a,sa,ar⟩ := S.alpha_fits
  have s : 0≤S.σ := mul_nonneg S.lapse_nonneg S.δ_pos.le
  have a1 : S.α≤1 := ar.trans (by unfold ρ; linarith only [S.δ_pos])
  have rel : 1-S.α=(1+S.ℓ)*S.δ := by
    have R := S.rho_from_mass
    unfold α ρ at *
    nlinarith only [R]
  have W : 0≤W1 S.δ (S.σ^2)-2*S.ℓ*S.δ^2 := by
    have e : 2*S.ℓ=S.u := by unfold ℓ; ring
    rw [e,←S.W_exact_scaled]
    exact mul_nonneg S.W_nonneg (sq_nonneg _)
  have e : Dz S.r S.δ S.σ S.t=dAtThreshold S.δ S.ℓ (S.σ^2) := by
    unfold Dz Az t dAtThreshold ℓ
    dsimp only
    rw [S.r_sq]
    ring
  have low : 0 < Dz S.r S.δ S.σ S.t := e.symm ▸
    source_last_square_positive S.δ_pos S.half_charge_small.1 S.half_charge_small.2 a a1 rel
      (sq_nonneg _) (pow_le_pow_left₀ s sa 2) W
  have inc := lastSquareCoeff_monotone (u:=S.r^2) (ρ:=S.ρ) (σ:=S.σ) (x:=S.σ^2)
    (δ:=S.δ) (m:=S.m) (sq_nonneg _) s (sa.trans ar)
    (by unfold ρ; ring)
    (by rw [S.r_sq,S.rho_from_mass]; unfold ℓ; ring) ht hz
  have co : 0 ≤ (z-S.t)*(4*S.σ*S.m*S.δ) :=
    mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) s) S.m_pos.le) S.δ_pos.le)
  change (z-S.t)*(4*S.σ*S.m*S.δ) ≤ Dz S.r S.δ S.σ z-Dz S.r S.δ S.σ S.t at inc
  exact low.trans_le (sub_nonneg.mp (co.trans inc))

end ActualPairSlot

#print axioms ActualPairSlot.half_charge_small
#print axioms ActualPairSlot.W_exact_scaled
#print axioms ActualPairSlot.same_fields_diagonal
#print axioms ActualPairSlot.same_fields_last_square_positive

end
end EMClassification.Tod3.PairedGeometry
