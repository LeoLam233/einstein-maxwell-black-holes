import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Any bounded sequence of genuine L² difference quotients admits a
single Riesz representative of all tested scalar limits. Working on
the subspace on which pairings actually converge avoids imposing
strong convergence, pointwise convergence, or a preselected weakly
convergent subsequence. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter
open scoped Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairingLimitSubspace (a : ℕ→H) : Submodule ℝ H where
  carrier := {v | ∃ r : ℝ,Tendsto (fun n=>inner ℝ (a n) v) atTop (𝓝 r)}
  zero_mem' := by
    refine ⟨0,?_⟩
    simp only [inner_zero_right,tendsto_const_nhds]
  add_mem' := by
    rintro v w ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c,by simpa only [inner_add_right] using hb.add hc⟩
  smul_mem' := by
    rintro r v ⟨b,hb⟩
    exact ⟨r*b,by simpa only [real_inner_smul_right] using hb.const_mul r⟩

def pairingLimitValue (a : ℕ→H) (v : pairingLimitSubspace a) : ℝ :=
  Classical.choose v.property

theorem pairingLimitValue_tendsto (a : ℕ→H) (v : pairingLimitSubspace a) :
    Tendsto (fun n=>inner ℝ (a n) (v:H)) atTop (𝓝 (pairingLimitValue a v)) :=
  Classical.choose_spec v.property

def pairingLimitLinear (a : ℕ→H) : pairingLimitSubspace a →ₗ[ℝ] ℝ where
  toFun := pairingLimitValue a
  map_add' v w := by
    exact tendsto_nhds_unique (pairingLimitValue_tendsto a (v+w))
      (by simpa only [Submodule.coe_add,inner_add_right] using
        (pairingLimitValue_tendsto a v).add (pairingLimitValue_tendsto a w))
  map_smul' r v := by
    change pairingLimitValue a (r • v)=r*pairingLimitValue a v
    exact tendsto_nhds_unique (pairingLimitValue_tendsto a (r • v))
      (by simpa only [Submodule.coe_smul,real_inner_smul_right] using
        (pairingLimitValue_tendsto a v).const_mul r)

theorem pairingLimitValue_norm_bound (a : ℕ→H) (C : ℝ) (h : ∀ n,‖a n‖≤C)
    (v : pairingLimitSubspace a) :
    ‖pairingLimitValue a v‖≤C*‖v‖ := by
  apply le_of_tendsto (pairingLimitValue_tendsto a v).norm
  filter_upwards with n
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (a n) (v:H)).trans
    (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))

theorem actual_bounded_pairing_limits_riesz [CompleteSpace H] (a : ℕ→H) (C : ℝ)
    (C₀ : 0≤C) (h : ∀ n,‖a n‖≤C) :
    ∃ g : H,‖g‖≤C ∧
      ∀ v : H,∀ b : ℝ,Tendsto (fun n=>inner ℝ (a n) v) atTop (𝓝 b)→inner ℝ g v=b := by
  let F := (pairingLimitLinear a).mkContinuous C (pairingLimitValue_norm_bound a C h)
  have B : ‖F‖≤C := F.opNorm_le_bound C₀ (pairingLimitValue_norm_bound a C h)
  obtain ⟨G,E,N⟩ := exists_extension_norm_eq (pairingLimitSubspace a) F
  let g := (InnerProductSpace.toDual ℝ H).symm G
  have gN : ‖g‖=‖G‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map G
  refine ⟨g,(gN.trans N).le.trans B,fun v b vb=>?_⟩
  let V : pairingLimitSubspace a := ⟨v,⟨b,vb⟩⟩
  have eq : pairingLimitValue a V=b :=
    tendsto_nhds_unique (pairingLimitValue_tendsto a V) vb
  calc
    inner ℝ g v = G v := InnerProductSpace.toDual_symm_apply
    _ = F V := E V
    _ = b := eq

#print axioms actual_bounded_pairing_limits_riesz
end
end EMClassification.Tod3.SpinWeak

