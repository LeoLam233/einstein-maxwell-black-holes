import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Independent scalar checks at three bottlenecks of §§12 and 13.
The sign of the inner flux holds on the entire admissible interval. -/
namespace C30RAudit.Graph
open Real
noncomputable section
set_option autoImplicit false

def u (B b x : ℝ) := B * x^b
def root (B b x : ℝ) := Real.sqrt (1-(u B b x)^2)
def flux (A B b x : ℝ) := -A*x*x^b / root B b x

theorem exact_flux {A B b x : ℝ} (hx : 0<x) (h : (u B b x)^2<1) :
    HasDerivAt (flux A B b) (-A*x^b*(1+b-(u B b x)^2)/(root B b x)^3) x := by
  have xp : HasDerivAt (fun t : ℝ => t^b) (b*x^b/x) x := by
    convert (Real.hasDerivAt_rpow_const (p:=b) (Or.inl hx.ne')) using 1
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  have du : HasDerivAt (u B b) (u B b x * b/x) x := by
    convert xp.const_mul B using 1
    · rfl
    · unfold u
      ring
  have dp : 0 < 1-(u B b x)^2 := sub_pos.mpr h
  have ds : HasDerivAt (root B b) (-(2 * u B b x * (u B b x*b/x))/(2*root B b x)) x := by
    change HasDerivAt (fun y => √(1-(u B b y)^2)) _ x
    simpa [root, sq, two_mul, add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm] using
      (((du.mul du).const_sub 1).sqrt (by simpa [sq] using dp.ne'))
  have sn : root B b x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr dp)
  have sr : root B b x ^2 = 1-u B b x ^2 := Real.sq_sqrt dp.le
  have num := (((hasDerivAt_id' x).const_mul (-A)).mul xp)
  convert num.div ds sn using 1
  · rfl
  · field_simp
    rw [sr,Pi.mul_apply]
    ring

theorem sign_and_jump {A B b x : ℝ} (hA : 0<A) (hb : 0<b) (hx : 0<x)
    (h : (u B b x)^2<1) :
    flux A B b x < 0 ∧ deriv (flux A B b) x < 0 := by
  have dr := (exact_flux (A:=A) hx h).deriv
  have hr : 0 < root B b x := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have hp : 0 < x^b := Real.rpow_pos_of_pos hx _
  constructor
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hx) hp) hr
  rw [dr]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp) (by linarith))
    (pow_pos hr 3)

-- The two scaled radial exponents used on the same shrinking filling.
theorem both_inner_models {p A B x : ℝ} (hp : 0<p) (p1 : p<1)
    (hA : 0<A) (hx : 0<x)
    (h : ∀ b ∈ ({p,1-p} : Set ℝ), (u B b x)^2<1) :
    ∀ b ∈ ({p,1-p} : Set ℝ), flux A B b x < 0 ∧ deriv (flux A B b) x < 0 := by
  intro b hb
  apply sign_and_jump hA _ hx (h b hb)
  rcases hb with hb|hb
  · exact hb.symm ▸ hp
  · rw [Set.mem_singleton_iff] at hb
    linarith

-- The coefficient 1/4 in the weighted angle bound is conservative.
theorem angle_surplus {dv k err lap : ℝ} (hk : 0 ≤ k)
    (grad : dv ≤ (1+1/20)*(2/3)*k+err)
    (ell : (1-1/20)*k-err-dv ≤ lap) :
    (1/4)*dv-(9/4)*err ≤ lap := by linarith

def gap (s N : ℝ) := (1+s)^4/4-(1-s^2)*N^2
def lower (δ : ℝ) := δ*(1+δ)^3/2

theorem both_rims {δ s η N : ℝ} (d0 : 0<δ) (ds : δ≤s) (s1 : s≤1) (e0 : 0≤η)
    (small : 2*η+η^2 < lower δ/2)
    (err : |N-(1+s)/2| ≤ η ∨ |N|≤η) :
    0 < lower δ ∧ lower δ/2 < gap s N := by
  have s0 := d0.trans_le ds
  have hp : 0 < lower δ := by unfold lower; positivity
  have mono : lower δ ≤ lower s := by
    unfold lower
    gcongr
  have hNs : N^2 ≤ ((1+s)/2+η)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+s)/2+η)]
    rcases err with eo | ei
    · rw [abs_le] at eo ⊢
      constructor <;> linarith
    linarith
  have hm : 0 ≤ 1-s^2 := by nlinarith
  have error : (1-s^2)*(N^2-((1+s)/2)^2) ≤ 2*η+η^2 := by
    apply le_trans (b:=(1-s^2)*(2*η+η^2))
    · apply mul_le_mul_of_nonneg_left _ hm
      nlinarith only [hNs,mul_le_mul_of_nonneg_right s1 e0]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  have identity : gap s N = lower s-(1-s^2)*(N^2-((1+s)/2)^2) := by
    unfold gap lower
    ring
  exact ⟨hp,by linarith⟩

-- On a compact block a fixed old clock works for all nearby parameters.
theorem temporal_margin {H h L C c t : ℝ} (h0 : 0<h) (hb : h≤H)
    (L0 : 0<L) (Lb : L≤C) (small : |t-c|<h/(2*C^2)) :
    -H/L^2+t-c < -h/(2*C^2) := by
  have C0 := L0.trans_le Lb
  have H0 := h0.trans_le hb
  have hi : h/C^2 ≤ H/L^2 := by gcongr
  have hs := (abs_lt.mp small).2
  have he : h/C^2 = 2*(h/(2*C^2)) := by ring
  rw [neg_div,neg_div]
  linarith only [hi,he,hs]

#print axioms exact_flux
#print axioms both_inner_models
#print axioms angle_surplus
#print axioms both_rims
#print axioms temporal_margin
end
end C30RAudit.Graph
