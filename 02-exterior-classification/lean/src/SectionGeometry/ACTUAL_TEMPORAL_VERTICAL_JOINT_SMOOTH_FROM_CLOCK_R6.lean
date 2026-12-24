import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_SCALED_FIXED_BOX_R3
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

theorem actualS1_true_autonomous_arcs_same_on_closed_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→E) (FS : ContDiff ℝ 1 F) {a b : ℝ} (f g : ℝ→E)
    (fD : ∀ t∈Icc a b,HasDerivAt f (F (f t)) t)
    (gD : ∀ t∈Icc a b,HasDerivAt g (F (g t)) t) (E0 : f a=g a) :
    EqOn f g (Icc a b) := by
  have fc : ContinuousOn f (Icc a b) :=
    fun t T=>(fD t T).continuousAt.continuousWithinAt
  have gc : ContinuousOn g (Icc a b) :=
    fun t T=>(gD t T).continuousAt.continuousWithinAt
  let K := f '' Icc a b ∪ g '' Icc a b
  have Kc : IsCompact K := (isCompact_Icc.image_of_continuousOn fc).union
    (isCompact_Icc.image_of_continuousOn gc)
  have FL : LocallyLipschitzOn K F := by
    intro x _
    obtain ⟨L,V,Vn,FL⟩ := (FS.contDiffAt (x:=x)).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds Vn,FL⟩
  obtain ⟨L,FL'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact Kc FL
  refine ODE_solution_unique_of_mem_Icc_right
    (v:=fun _=>F) (s:=fun _=>K) (fun _ _=>FL') fc ?_ ?_ gc ?_ ?_ E0
  · exact fun t T=>(fD t (Ico_subset_Icc_self T)).hasDerivWithinAt
  · exact fun t T=>Or.inl ⟨t,Ico_subset_Icc_self T,rfl⟩
  · exact fun t T=>(gD t (Ico_subset_Icc_self T)).hasDerivWithinAt
  · exact fun t T=>Or.inr ⟨t,Ico_subset_Icc_self T,rfl⟩

/-- The actual original trajectory family is jointly smooth. The
chosen rescaled fixed-endpoint map is identified with it by ODE
uniqueness, not by assuming any joint differentiability of paths. -/
theorem actualS1_true_vertical_flow_joint_smooth_from_actual_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (F : E→E) (FS : ContDiff ℝ ∞ F) (q : E) (O : Set E) (Oo : IsOpen O) (qO : q∈O)
    (τ : ℝ) (τ0 : 0<τ) (Φ : E×ℝ→E)
    (Z : ∀ x∈O,Φ (x,0)=x)
    (D : ∀ x∈O,∀ t∈Ioo (-τ) τ,HasDerivAt (fun s=>Φ (x,s)) (F (Φ (x,t))) t) :
    ∃ W : Set (E×ℝ),IsOpen W ∧ (q,0)∈W ∧ W⊆O×ˢIoo (-τ) τ ∧
      ContDiffOn ℝ ∞ Φ W := by
  obtain ⟨T,T0,U,Uo,qU,arc,A0,AD,AS⟩ := actualS1_true_vertical_scaled_fixed_box F FS q
  let Λ : E×ℝ→ℝ×E := fun z=>(z.2/T,z.1)
  have Λs : ContDiff ℝ ∞ Λ := (contDiff_snd.div_const T).prodMk contDiff_fst
  let W := (O×ˢIoo (-τ) τ)∩Λ ⁻¹' U
  refine ⟨W,(Oo.prod isOpen_Ioo).inter (Uo.preimage Λs.continuous),
    ⟨⟨qO,neg_lt_zero.mpr τ0,τ0⟩,by simpa [Λ] using qU⟩,inter_subset_left,?_⟩
  have S := AS.comp Λs.contDiffOn (show MapsTo Λ W U from fun _ X=>X.2)
  apply S.congr
  intro z X
  let l := z.2/T
  have lU : (l,z.1)∈U := X.2
  have span (t : ℝ) (tT : t∈Icc (0:ℝ) T) : l*t∈Ioo (-τ) τ := by
    have Q : t/T≤1 := (div_le_iff₀ T0).2 (by simpa using tT.2)
    have A : |l*t|≤|z.2| := by
      rw [show l*t=z.2*(t/T) from by unfold l; ring,abs_mul,
        abs_of_nonneg (div_nonneg tT.1 T0.le)]
      exact (mul_le_mul_of_nonneg_left Q (abs_nonneg _)).trans_eq (mul_one _)
    exact abs_lt.mp (A.trans_lt (abs_lt.mpr X.1.2))
  have arcD (t : ℝ) (I : t∈Icc (0:ℝ) T) :
      HasDerivAt (arc (l,z.1)) (l • F (arc (l,z.1) t)) t :=
    AD (l,z.1) lU t ⟨(neg_nonpos.mpr T0.le).trans I.1,I.2⟩
  have oldD (t : ℝ) (I : t∈Icc (0:ℝ) T) :
      HasDerivAt (fun r=>Φ (z.1,l*r)) (l • F (Φ (z.1,l*t))) t := by
    have td : HasDerivAt (fun r : ℝ=>l*r) l t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul l
    exact (D z.1 X.1.1 (l*t) (span t I)).scomp t td
  have E0 : Φ (z.1,l*0)=arc (l,z.1) 0 := by rw [mul_zero,Z z.1 X.1.1,A0 _ lU]
  have FS' : ContDiff ℝ 1 (fun x=>l • F x) := contDiff_const.smul (FS.of_le (by simp))
  have H := actualS1_true_autonomous_arcs_same_on_closed_interval
    (fun x=>l • F x) FS' _ _ oldD arcD E0 (show T∈Icc 0 T from ⟨T0.le,le_rfl⟩)
  have R : l*T=z.2 := div_mul_cancel₀ _ T0.ne'
  change Φ (z.1,l*T)=arc (l,z.1) T at H
  rw [R] at H
  exact H

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_autonomous_arcs_same_on_closed_interval
#print axioms EMClassification.Tod4.actualS1_true_vertical_flow_joint_smooth_from_actual_arcs
