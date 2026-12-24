import TOD4_TOD5_S1_ACTUAL_THE_SAME_CONTACT_LINE_NEEDS_ONLY_THE_ACTUAL_CLOSED_CHORD_IN_ITS_NATIVE_VISIBLE_SCREEN

open Set Filter Function Topology Metric
open scoped Topology NNReal
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem actualS1_same_single_contact_room_gives_local_true_Lipschitz
    (O : Set E) (Oo : IsOpen O) (p : E) (P : p∈O)
    (w g : E→ℝ) (wC : ContinuousOn w O) (K : ℝ≥0)
    (gL : LipschitzOnWith K g O)
    (smooth : ∀ x∈O,w x≠g x→DifferentiableAt ℝ w x ∧ ‖fderiv ℝ w x‖≤K) :
    ∃ r>0,ball p r⊆O ∧ LipschitzOnWith K w (ball p r) := by
  obtain ⟨r,r₀,sub⟩ := Metric.mem_nhds_iff.mp (Oo.mem_nhds P)
  refine ⟨r,r₀,sub,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y Y z Z
  let γ : ℝ→E := fun t=>y+t•(z-y)
  let f := w∘γ
  let h := g∘γ
  let L := (K:ℝ)*‖z-y‖
  have go (t : ℝ) (T : t∈Icc (0:ℝ) 1) : γ t∈O := by
    apply sub
    have B := (convex_ball p r) Y Z (sub_nonneg.mpr T.2) T.1 (by ring : 1-t+t=1)
    convert B using 1
    dsimp only [γ]
    rw [sub_smul,one_smul,smul_sub]
    abel
  have γC : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have fC : ContinuousOn f (Icc (0:ℝ) 1) := wC.comp γC.continuousOn go
  have hC : ContinuousOn h (Icc (0:ℝ) 1) := gL.continuousOn.comp γC.continuousOn go
  have gD (t : ℝ) (T : t∈Ioo (0:ℝ) 1) (N : f t≠h t) :
      DifferentiableAt ℝ f t∧|deriv f t|≤L := by
    have γD : HasDerivAt γ (z-y) t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const (z-y)).const_add y)
    obtain ⟨D,C⟩ := smooth (γ t) (go t (Ioo_subset_Icc_self T)) N
    have A := D.hasFDerivAt.comp_hasDerivAt t γD
    refine ⟨A.differentiableAt,?_⟩
    rw [A.deriv,←Real.norm_eq_abs]
    exact ((fderiv ℝ w (γ t)).le_opNorm (z-y)).trans
      (mul_le_mul_of_nonneg_right C (norm_nonneg _))
  have gh (s : ℝ) (S : s∈Icc (0:ℝ) 1) (t : ℝ) (T : t∈Icc (0:ℝ) 1) (ST : s≤t) :
      |h t-h s|≤L*(t-s) := by
    have G := gL.dist_le_mul (γ t) (go t T) (γ s) (go s S)
    have e : γ t-γ s=(t-s)•(z-y) := by dsimp only [γ]; rw [sub_smul]; abel
    rw [Real.dist_eq,dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ST)] at G
    exact G.trans_eq (by dsimp only [L]; ring)
  have A := actualS1_same_native_weak_contact_chord_keeps_its_Lipschitz_price_using_only_relative_continuity
    f h 0 1 L zero_le_one fC hC gD gh
  have γ₀ : γ 0=y := by simp [γ]
  have γ₁ : γ 1=z := by simp [γ]
  rw [Real.dist_eq,abs_sub_comm,dist_eq_norm,norm_sub_rev]
  change |w z-w y|≤L
  change |w (γ 1)-w (γ 0)|≤L*(1-0) at A
  rwa [γ₀,γ₁,sub_zero,mul_one] at A

/-- In a genuine open positive-gap room, continuity rules out
one of the two contacts locally. The one-contact real chord
argument then gives the same weak Lipschitz cone price, including
infinitely many switches between the retained cut and that face. -/
theorem actualS1_same_weak_height_has_local_Lipschitz_price_on_every_open_strictly_visible_screen
    (O : Set E) (Oo : IsOpen O) (lo hi w : E→ℝ) (K : ℝ≥0)
    (loL : LipschitzOnWith K lo O) (hiL : LipschitzOnWith K hi O)
    (wC : ContinuousOn w O)
    (gap : ∀ x∈O,lo x<hi x) (bounds : ∀ x∈O,lo x≤w x∧w x≤hi x)
    (int : ∀ x∈O,lo x<w x→w x<hi x→DifferentiableAt ℝ w x ∧ ‖fderiv ℝ w x‖≤K) :
    ∀ p∈O,∃ r>0,ball p r⊆O ∧ LipschitzOnWith K w (ball p r) := by
  intro p P
  by_cases B : w p<hi p
  · have Q : ∀ᶠ y in 𝓝 p,y∈O ∧ w y<hi y := by
      exact (Oo.eventually_mem P).and (((wC p P).continuousAt (Oo.mem_nhds P)).eventually_lt
        ((hiL.continuousOn p P).continuousAt (Oo.mem_nhds P)) B)
    obtain ⟨V,HV,Vo,PV⟩ := _root_.mem_nhds_iff.mp Q
    have sub : V⊆O := fun x X=>(HV X).1
    obtain ⟨r,r₀,R,L⟩ := actualS1_same_single_contact_room_gives_local_true_Lipschitz V Vo p PV
      w lo (wC.mono sub) K (loL.mono sub)
      (fun x X N=>int x (sub X) (lt_of_le_of_ne (bounds x (sub X)).1 (Ne.symm N)) (HV X).2)
    exact ⟨r,r₀,R.trans sub,L⟩
  · have B' : lo p<w p := (gap p P).trans_le (le_of_not_gt B)
    have Q : ∀ᶠ y in 𝓝 p,y∈O ∧ lo y<w y := by
      exact (Oo.eventually_mem P).and (((loL.continuousOn p P).continuousAt (Oo.mem_nhds P)).eventually_lt
        ((wC p P).continuousAt (Oo.mem_nhds P)) B')
    obtain ⟨V,HV,Vo,PV⟩ := _root_.mem_nhds_iff.mp Q
    have sub : V⊆O := fun x X=>(HV X).1
    obtain ⟨r,r₀,R,L⟩ := actualS1_same_single_contact_room_gives_local_true_Lipschitz V Vo p PV
      w hi (wC.mono sub) K (hiL.mono sub)
      (fun x X N=>int x (sub X) (HV X).2 (lt_of_le_of_ne (bounds x (sub X)).2 N))
    exact ⟨r,r₀,R.trans sub,L⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_weak_height_has_local_Lipschitz_price_on_every_open_strictly_visible_screen
