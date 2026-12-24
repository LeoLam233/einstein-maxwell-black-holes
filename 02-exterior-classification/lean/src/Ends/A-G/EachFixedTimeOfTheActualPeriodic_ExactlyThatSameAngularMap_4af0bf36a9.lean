import C30RSeatEndsTheActualCountedOrbitLogarithmAndItsOwnZeroTimeExponentialDetermineOneOriginalStationaryAffineTimeThatReadsEveryCoRotatingMaterialTimeOnTheEntireDeepSaturatedEnd
open Set Function Filter
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- For a specified stationary angular displacement choose a dilation sampling
that very displacement, not just a nearby angular return. In physical time its
step is 1/ε, but the two scaled observation times can remain exactly 0 and 1. -/
theorem each_true_time_of_a_periodic_material_angular_motion_is_exactly_the_angular_step_of_a_positive_vanishing_sequence_of_spacetime_dilations
 {C:Type*}(P:StationaryFlow C)(T:ℝ)(tp:0<T)(period:∀y,P.eval T y=y)(s:ℝ):
 ∃ε:ℕ→ℝ,(∀n,ε n∈Ioo (0:ℝ) 1) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀n y,P.eval (ε n)⁻¹ y=P.eval s y:=by
 obtain ⟨N,hn⟩:=exists_nat_gt ((1-s)/T)
 let t:=fun n:ℕ=>s+(N:ℝ)*T+(n:ℝ)*T
 have hN:1<s+(N:ℝ)*T:=by have z:=(div_lt_iff₀ tp).mp hn;linarith
 have large(n:ℕ):1<t n:=by have hn:0≤(n:ℝ)*T:=mul_nonneg (Nat.cast_nonneg _) tp.le;dsimp only [t];linarith
 have nt:∀n:ℕ,∀y:C,P.eval ((n:ℝ)*T) y=y:=by
   intro n;induction n with
   | zero=>intro y;simp [P.zero]
   | succ n ih=>intro y;rw [Nat.cast_succ,add_mul,one_mul,P.add,period,ih]
 have inf:Tendsto t atTop atTop:=by
   refine tendsto_atTop.2 (fun B=>?_)
   obtain ⟨m,hm⟩:=exists_nat_gt ((B-(s+(N:ℝ)*T))/T)
   filter_upwards [eventually_ge_atTop m] with n h
   have hh:(m:ℝ)≤(n:ℝ):=by exact_mod_cast h
   have hm':=(div_lt_iff₀ tp).mp hm;have nn:=mul_le_mul_of_nonneg_right hh tp.le
   change B≤s+(N:ℝ)*T+(n:ℝ)*T;linarith
 refine ⟨fun n=>(t n)⁻¹,?_,tendsto_inv_atTop_zero.comp inf,?_⟩
 · intro n;exact ⟨inv_pos.mpr (zero_lt_one.trans (large n)),(inv_lt_one₀ (zero_lt_one.trans (large n))).mpr (large n)⟩
 · intro n y;rw [inv_inv];change P.eval (s+(N:ℝ)*T+(n:ℝ)*T) y=_;rw [P.add,nt,P.add,nt]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_true_time_of_a_periodic_material_angular_motion_is_exactly_the_angular_step_of_a_positive_vanishing_sequence_of_spacetime_dilations
