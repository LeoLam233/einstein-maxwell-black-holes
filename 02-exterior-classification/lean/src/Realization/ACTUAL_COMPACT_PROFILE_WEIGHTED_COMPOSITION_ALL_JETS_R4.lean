import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_UNIT_DIRECTION_WEIGHTED_ALL_JETS_R2
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A genuine compactified coefficient profile has uniformly controlled
ordinary Euclidean jets after composing with its actual exterior map.
The radial derivative weights, including the critical derivative order,
are carried by the inner map. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000

variable {F G:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem original_actual_compact_profile_has_all_radius_weighted_jets
    (R:ℝ) (R₀:1≤R) (u:SpaceModel→F) (v:F→G) (U:Set F) (K:Set F)
    (Uo:IsOpen U) (KC:IsCompact K) (KU:K⊆U)
    (V:ContDiffOn ℝ ∞ v U) (W:ContDiffOn ℝ ∞ u {x|R<‖x‖})
    (H:MapsTo u {x|R<‖x‖} K)
    (Pu:∀i:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ i u x‖≤C/‖x‖^i) :
    ∀n:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ n (v∘u) x‖≤C/‖x‖^n := by
  intro n
  let T:Set SpaceModel:={x|R<‖x‖}
  have To:IsOpen T:=isOpen_lt continuous_const continuous_norm
  have M : MapsTo u T U:=fun x X=>KU (H X)
  have C₀ (i:Fin (n+1)) : ∃C>0,∀z∈K,‖iteratedFDeriv ℝ i.val v z‖≤C := by
    have c := (ContinuousOn.continuousOn_iteratedFDeriv V Uo (by simp : (i.val:ℕ∞ω)≤∞)).norm.mono KU
    obtain ⟨A,D⟩:=KC.bddAbove_image c
    exact ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun z Z=>(D (mem_image_of_mem _ Z)).trans (le_max_right _ _)⟩
  choose C Cpos Cv using C₀
  choose D Dpos Du using (fun i:Fin (n+1)=>Pu i.val)
  let C₁:=1+∑i:Fin (n+1),C i
  let D₁:=1+∑i:Fin (n+1),D i
  have c (i:Fin (n+1)):C i≤C₁:=by
    have t := Finset.single_le_sum (f:=C) (fun i _=>(Cpos i).le) (Finset.mem_univ i)
    unfold C₁
    linarith only [t]
  have d (i:Fin (n+1)):D i≤D₁:=by
    have t := Finset.single_le_sum (f:=D) (fun i _=>(Dpos i).le) (Finset.mem_univ i)
    unfold D₁
    linarith only [t]
  have cn : 0<C₁:=add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>(Cpos i).le))
  have dn : 1≤D₁:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>(Dpos i).le))
  refine ⟨(n.factorial:ℝ)*C₁*D₁^n,mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) cn)
    (pow_pos (zero_lt_one.trans_le dn) _),?_⟩
  intro x X
  have X₀ : 0<‖x‖:=zero_lt_one.trans (R₀.trans_lt X)
  have XU : u x∈U:=M X
  have vD (i:ℕ) :
      iteratedFDerivWithin ℝ i v U (u x)=iteratedFDeriv ℝ i v (u x):=
    iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((V.contDiffAt (Uo.mem_nhds XU)).of_le (by simp)) XU
  have uD (i:ℕ) : iteratedFDerivWithin ℝ i u T x=iteratedFDeriv ℝ i u x:=
    iteratedFDerivWithin_eq_iteratedFDeriv To.uniqueDiffOn ((W.contDiffAt (To.mem_nhds X)).of_le (by simp)) X
  have Uc : ContDiffOn ℝ ∞ (v∘u) T := V.comp W M
  have CD : iteratedFDerivWithin ℝ n (v∘u) T x=iteratedFDeriv ℝ n (v∘u) x:=
    iteratedFDerivWithin_eq_iteratedFDeriv To.uniqueDiffOn ((Uc.contDiffAt (To.mem_nhds X)).of_le (by simp)) X
  have NN (i:ℕ) (hi:i≤n) : ‖iteratedFDerivWithin ℝ i v U (u x)‖≤C₁:=by
    rw [vD]
    let z:Fin (n+1):=⟨i,Nat.lt_succ_of_le hi⟩
    exact (Cv z (u x) (H X)).trans (c z)
  have WW (i:ℕ) (h₀ : (1 : ℕ) ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i u T x‖≤(D₁/‖x‖)^i:=by
    rw [uD,div_pow]
    let z:Fin (n+1):=⟨i,Nat.lt_succ_of_le hi⟩
    refine (Du z x X).trans (div_le_div_of_nonneg_right ((d z).trans ?_) (pow_nonneg X₀.le _))
    simpa only [pow_one] using (pow_le_pow_right₀ dn h₀)
  have W₀ := norm_iteratedFDerivWithin_comp_le V W (by simp : (n:ℕ∞ω)≤∞)
    Uo.uniqueDiffOn To.uniqueDiffOn M X NN WW
  rw [CD,div_pow,←mul_div_assoc] at W₀
  exact W₀

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_compact_profile_has_all_radius_weighted_jets
