import TOD4_TOD5_S1_ACTUAL_LOCAL_TRUE_WEAK_LIPSCHITZ_PRICES_PASTE_ALONG_A_WHOLE_BUFFERED_CLOSED_NATIVE_CHORD

open Set Filter Function Topology Metric
open scoped Topology NNReal
namespace EMClassification.Tod4
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the true flattened positive-gap half-space, the local
weak slope price gives the same distance bound on every whole
positive straight chord, and relative continuity gives it on the
closed visible half-screen. The argument only uses the actual
positive part of the screen, not an independently extended
weak graph outside it. -/
theorem actualS1_same_local_weak_height_price_extends_from_flat_positive_screen_to_its_true_relative_closure
    (O : Set E) (conv : Convex ℝ O) (f : E→ℝ) (C : ContinuousOn f (closure O)) (L : ℝ≥0)
    (localLip : ∀ p∈O,∃ r>0,LipschitzOnWith L f (O∩ball p r)) :
    LipschitzOnWith L f (closure O) := by
  have inside : LipschitzOnWith L f O := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x X y Y
    let γ : ℝ→E := fun t=>x+t•(y-x)
    let w := f∘γ
    let K := (L:ℝ)*‖y-x‖
    have γO (t : ℝ) (T : t∈Icc (0:ℝ) 1) : γ t∈O := by
      have A := conv X Y (sub_nonneg.mpr T.2) T.1 (by ring : 1-t+t=1)
      convert A using 1
      dsimp only [γ]
      rw [sub_smul,one_smul,smul_sub]
      abel
    have γC : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have wc : ContinuousOn w (Icc 0 1) :=
      C.comp γC.continuousOn (fun t T=>subset_closure (γO t T))
    have work (t : ℝ) (T : t∈Icc (0:ℝ) 1) :
        ∀ᶠ s in 𝓝 t,s∈Icc (0:ℝ) 1→t≤s→|w s-w t|≤K*(s-t) := by
      obtain ⟨r,r₀,R⟩ := localLip (γ t) (γO t T)
      have tc : γ t∈ball (γ t) r := mem_ball_self r₀
      filter_upwards [γC.continuousAt.tendsto.eventually (isOpen_ball.eventually_mem tc)] with s S
      intro sI ts
      have A := R.dist_le_mul _ (show γ s∈O∩ball (γ t) r from ⟨γO s sI,S⟩)
        _ (show γ t∈O∩ball (γ t) r from ⟨γO t T,tc⟩)
      have Γ : γ s-γ t=(s-t)•(y-x) := by dsimp [γ]; rw [sub_smul]; abel
      rw [Real.dist_eq,dist_eq_norm,Γ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ts)] at A
      exact A.trans_eq (by dsimp only [K]; ring)
    have W := actualS1_true_relative_local_lipschitz_price_on_closed_chord_pastes_to_its_endpoints
      w 0 1 K zero_le_one wc work
    have γ₀ : γ 0=x := by simp [γ]
    have γ₁ : γ 1=y := by simp [γ]
    change |f (γ 1)-f (γ 0)|≤K*(1-0) at W
    rw [γ₀,γ₁,sub_zero,mul_one] at W
    rw [Real.dist_eq,abs_sub_comm,dist_eq_norm,norm_sub_rev]
    exact W
  have kn (x y : E) (X : x∈closure O) (Y : y∈O) :
      dist (f x) (f y)≤(L:ℝ)*dist x y := by
    let _ : (𝓝[O] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp X
    have H : ContinuousWithinAt f O x := (C x X).mono subset_closure
    exact le_of_tendsto_of_tendsto (H.tendsto.dist tendsto_const_nhds)
      ((continuous_id.continuousWithinAt.tendsto.dist tendsto_const_nhds).const_mul (L:ℝ))
      ((show ∀ᶠ z in 𝓝[O] x,z∈O from self_mem_nhdsWithin).mono (fun z Z=>inside.dist_le_mul _ Z _ Y))
  apply LipschitzOnWith.of_dist_le_mul
  intro x X y Y
  let _ : (𝓝[O] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp Y
  have H : ContinuousWithinAt f O y := (C y Y).mono subset_closure
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist H.tendsto)
    ((tendsto_const_nhds.dist (continuous_id.continuousWithinAt.tendsto)).const_mul (L:ℝ))
    ((show ∀ᶠ z in 𝓝[O] y,z∈O from self_mem_nhdsWithin).mono (fun z Z=>kn x z X Z))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_local_weak_height_price_extends_from_flat_positive_screen_to_its_true_relative_closure
