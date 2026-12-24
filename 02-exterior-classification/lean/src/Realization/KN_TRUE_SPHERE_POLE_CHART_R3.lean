import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_METRIC_AND_POTENTIAL_R4
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The north and south patches used by the *same* physical KN
collars. The actual chart image has unit Euclidean sphere norm;
off-axis points accumulate at the polar center. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def originalPoleDisk : Set (ℝ×ℝ) := {z|z.1^2+z.2^2<1}

def originalPoleCartesian (s:ℝ) (z:ℝ×ℝ) : Fin 3→ℝ :=
  ![z.1,z.2,s*Real.sqrt (1-z.1^2-z.2^2)]

theorem kn_original_pole_disk_open : IsOpen originalPoleDisk := by
  change IsOpen ((fun z:ℝ×ℝ=>z.1^2+z.2^2) ⁻¹' Iio (1:ℝ))
  exact continuous_fst.pow 2 |>.add (continuous_snd.pow 2) |>.isOpen_preimage _ isOpen_Iio

theorem kn_original_pole_cartesian_same_unit_sphere
    (s:ℝ) (S:s=1∨s= -1) (z:ℝ×ℝ) (h:z∈originalPoleDisk) :
    (originalPoleCartesian s z 0)^2+(originalPoleCartesian s z 1)^2+
      (originalPoleCartesian s z 2)^2=1 := by
  change z.1^2+z.2^2<1 at h
  have a : 0≤1-z.1^2-z.2^2 := by linarith
  have ss : s^2=1 := by rcases S with rfl|rfl <;> norm_num
  change z.1^2+z.2^2+(s*Real.sqrt _)^2=1
  rw [mul_pow,ss,one_mul,Real.sq_sqrt a]
  ring

theorem kn_original_pole_cartesian_smooth (s:ℝ) (i:Fin 3) :
    ContDiffOn ℝ ∞ (fun z=>originalPoleCartesian s z i) originalPoleDisk := by
  intro z h
  apply ContDiffAt.contDiffWithinAt
  have P : 0<1-z.1^2-z.2^2 := by
    change z.1^2+z.2^2<1 at h
    linarith
  fin_cases i
  · exact contDiff_fst.contDiffAt
  · exact contDiff_snd.contDiffAt
  · have b : ContDiffAt ℝ ∞ (fun a:ℝ×ℝ=>1-a.1^2-a.2^2) z :=
      (contDiffAt_const.sub (contDiff_fst.contDiffAt.pow 2)).sub (contDiff_snd.contDiffAt.pow 2)
    exact contDiffAt_const.mul (b.sqrt P.ne')

theorem kn_original_pole_chart_has_actual_offaxis_accumulation (s:ℝ) :
    ∃ z:ℕ→ℝ×ℝ, Tendsto z atTop (𝓝 (0,0)) ∧
      ∀ k,z k∈originalPoleDisk ∧ originalPoleCartesian s (z k) 0≠0 := by
  let z : ℕ→ℝ×ℝ := fun k=>(1/((k:ℝ)+2),0)
  refine ⟨z,?_,?_⟩
  · have h₀ : Tendsto (fun k:ℕ=>(k:ℝ)+2) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) b] with k hk
      linarith
    have h := tendsto_inv_atTop_zero.comp h₀
    exact (by simpa only [one_div,Function.comp_def,z] using h.prodMk_nhds tendsto_const_nhds)
  · intro k
    have H : (1:ℝ)<(k:ℝ)+2 := by have N : (0:ℝ)≤k := Nat.cast_nonneg _; linarith
    have p : 0<1/((k:ℝ)+2) := one_div_pos.mpr (zero_lt_one.trans H)
    have q : 1/((k:ℝ)+2)<1 := (div_lt_one (zero_lt_one.trans H)).2 H
    constructor
    · change (1/((k:ℝ)+2))^2+(0:ℝ)^2<1
      nlinarith only [p,q,mul_lt_mul_of_pos_right q p]
    · change 1/((k:ℝ)+2)≠0
      exact p.ne'

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_pole_disk_open
#print axioms EMClassification.KNConverse.kn_original_pole_cartesian_same_unit_sphere
#print axioms EMClassification.KNConverse.kn_original_pole_cartesian_smooth
#print axioms EMClassification.KNConverse.kn_original_pole_chart_has_actual_offaxis_accumulation
