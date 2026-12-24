import TOD4_GRAPH_ACTUAL_OUTER_SAME_LOG_TAIL_SCALED_FINITE_WORDS_R3
import integration_tod3.RestActualMassPoleHarmonic

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- The same radial pole retains all true bounded Cartesian jets on
the fixed annuli. The center direction is genuinely normalized from x,
not a chosen unrelated angular vector. -/
theorem actualOuter_same_scaled_radial_monopole_has_uniform_physical_words
    (μ : ℝ) (N : ℕ) :
    ∃ C≥0,∀ x : SpaceModel,x≠0→∀ y∈ball (0:SpaceModel) 2,∀ I : List Ix3,I.length≤N→
      |actualGraphIteratedAxisDerivative I
        (fun z=>‖x‖*restActualPureMonopole μ (actualGraphOuterDilation x (‖x‖/4) z)) y|≤C := by
  classical
  let O := {w : SpaceModel | w≠0}
  have Oo : IsOpen O := isOpen_compl_singleton
  let U := ball (0:SpaceModel) 2
  let K := closedBall (0:SpaceModel) 2∩{w : SpaceModel | 1/2≤‖w‖}
  have Kc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have KO : K⊆O := by
    intro y Y e
    have P := Y.2
    change (1/2:ℝ)≤‖y‖ at P
    rw [e,norm_zero] at P
    norm_num at P
  let f := restActualPureMonopole μ
  have S : ContDiffOn ℝ ∞ f O :=
    fun y Y=>(rest_actual_pole_smooth_on_nonzero μ y Y).contDiffWithinAt
  have bounds (I : List Ix3) : ∃ D≥0,∀ z∈K,|actualGraphIteratedAxisDerivative I f z|≤D := by
    have F := actualGraph_same_smooth_height_words_regular O Oo f S I
    obtain ⟨D,DD⟩ := Kc.exists_bound_of_continuousOn (F.continuousOn.mono KO)
    exact ⟨max D 0,le_max_right _ _,fun z Z=>(le_of_eq (Real.norm_eq_abs _).symm).trans
      ((DD z Z).trans (le_max_left _ _))⟩
  let J := Σ j : Fin (N+1),Fin j.val→Ix3
  let word : J→List Ix3 := fun j=>List.ofFn j.2
  choose D D0 B using fun j : J=>bounds (word j)
  let A := ∑ j : J,D j
  have A0 : 0≤A := Finset.sum_nonneg (fun j _=>D0 j)
  refine ⟨A,A0,fun x X y Y I In=>?_⟩
  let r := ‖x‖
  have r0 : 0<r := norm_pos_iff.mpr X
  let d := r⁻¹ • x
  have d1 : ‖d‖=1 := by
    dsimp only [d]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r0)]
    exact inv_mul_cancel₀ r0.ne'
  let F := actualGraphOuterDilation d (1/4)
  have cmp (z : SpaceModel) (Z : z∈U) : 1/2≤‖F z‖ ∧ ‖F z‖≤2 := by
    have P := rest_actual_outer_affine_annulus_comparability d z (by rw [d1]; exact zero_lt_one) Z
    simpa only [d1,mul_one,F,actualGraphOuterDilation,restScaledAnnularMap] using P
  have FK : MapsTo F U K := fun z Z=>⟨by rw [mem_closedBall,dist_zero_right]; exact (cmp z Z).2,(cmp z Z).1⟩
  have FO : MapsTo F U O := fun z Z=>KO (FK Z)
  have ind : EqOn (fun z=>r*f (actualGraphOuterDilation x (r/4) z)) (fun z=>1*f (F z)) U := by
    intro z Z
    have D : actualGraphOuterDilation x (r/4) z=r • F z := by
      simp only [actualGraphOuterDilation,F,d,smul_add,smul_smul,mul_inv_cancel₀ r0.ne',one_smul]
      rw [show r*(1/4:ℝ)=r/4 by ring]
    have hf : ‖F z‖≠0 := ((by norm_num : (0:ℝ)<1/2).trans_le (cmp z Z).1).ne'
    change r*f (actualGraphOuterDilation x (r/4) z)=1*f (F z)
    rw [D]
    simp only [f,restActualPureMonopole,norm_smul,Real.norm_eq_abs,abs_of_pos r0,one_mul]
    field_simp [r0.ne',hf]
  have eq (J : List Ix3) : EqOn (actualGraphIteratedAxisDerivative J (fun z=>r*f (actualGraphOuterDilation x (r/4) z)))
      (actualGraphIteratedAxisDerivative J (fun z=>1*f (F z))) U := by
    induction J with
    | nil => exact ind
    | cons i I ih =>
      intro y Y
      change fderiv ℝ _ y (endUnitAxis i)=fderiv ℝ _ y (endUnitAxis i)
      have E : (actualGraphIteratedAxisDerivative I (fun z=>r*f (actualGraphOuterDilation x (r/4) z))) =ᶠ[𝓝 y]
          (actualGraphIteratedAxisDerivative I (fun z=>1*f (F z))) :=
        (show ∀ᶠ z in 𝓝 y,z∈U from isOpen_ball.eventually_mem Y).mono fun z Z=>ih Z
      rw [E.fderiv_eq]
  rw [eq I Y]
  rw [actualGraph_outer_same_height_axis_words_scale d (1/4) 1 f O U Oo isOpen_ball FO S I Y,
    one_mul,abs_mul,abs_of_nonneg (pow_nonneg (by norm_num) _)]
  let j : J := ⟨⟨I.length,Nat.lt_succ_of_le In⟩,I.get⟩
  have jI : word j=I := List.ofFn_get I
  have P := B j (F y) (FK Y)
  rw [jI] at P
  have H : |actualGraphIteratedAxisDerivative I f (F y)|≤A :=
    P.trans (Finset.single_le_sum (fun j _=>D0 j) (Finset.mem_univ j))
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_scaled_radial_monopole_has_uniform_physical_words
