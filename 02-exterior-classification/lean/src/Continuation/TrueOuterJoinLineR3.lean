import C30RLead14AngularScaleInvariantClock

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

set_option maxHeartbeats 0 in
/-- Once the genuinely signed outer-double chart has a radial line
joining the two retained old copies, the same smooth metric produces
both real crossing paths. Compact extrema supply all the quantitative
prices; the causal travel is not a further hypothesis. -/
theorem c30rLead14_one_true_signed_outer_join_line_pays_both_cross_copy_paths
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (f : ℝ→B) (O : Set ℝ) (Oo : IsOpen O) (cont : Icc (0:ℝ) 1⊆O)
    (S : ContMDiffOn RModel CutModel 1 f O)
    (tc : ContinuousOn (fun r=>filledADMShiftPair (A (f r)) (h (f r)) (Z (f r)) 1 (1,0) (1,0))
      (Icc (0:ℝ) 1))
    (timelike : ∀ r∈Icc (0:ℝ) 1,
      filledADMShiftPair (A (f r)) (h (f r)) (Z (f r)) 1 (1,0) (1,0)<0)
    (hc : ContinuousOn (fun r=>
      let W : SpaceModel := mfderiv RModel CutModel f r (show ℝ from 1)
      h (f r) (Z (f r)) W+h (f r) W (Z (f r))) (Icc (0:ℝ) 1))
    (hd : ContinuousOn (fun r=>
      let W : SpaceModel := mfderiv RModel CutModel f r (show ℝ from 1)
      h (f r) W W) (Icc (0:ℝ) 1)) :
    ∃ k>0,
      actualFillingOriginalSplitPiece A h Z 1 (0,f 0) (k,f 1) ∧
      actualFillingOriginalSplitPiece A h Z 1 (0,f 1) (k,f 0) := by
  let J := Icc (0:ℝ) 1
  have r₀ : (0:ℝ)∈J := ⟨le_rfl,zero_le_one⟩
  have r₁ : (1:ℝ)∈J := ⟨zero_le_one,le_rfl⟩
  obtain ⟨p,pJ,best⟩ := isCompact_Icc.exists_isMaxOn ⟨0,r₀⟩ tc
  obtain ⟨r,rJ,maxc⟩ := isCompact_Icc.exists_isMaxOn ⟨0,r₀⟩ hc.abs
  obtain ⟨s,sJ,maxd⟩ := isCompact_Icc.exists_isMaxOn ⟨0,r₀⟩ hd
  let W (r : ℝ) : SpaceModel := mfderiv RModel CutModel f r (show ℝ from 1)
  let L (r : ℝ) := filledADMShiftPair (A (f r)) (h (f r)) (Z (f r)) 1 (1,0) (1,0)
  let C (r : ℝ) := h (f r) (Z (f r)) (W r)+h (f r) (W r) (Z (f r))
  let D (r : ℝ) := h (f r) (W r) (W r)
  let δ := -L p
  let M := max |C r| (D s)
  have δ0 : 0<δ := neg_pos.mpr (timelike p pJ)
  have M0 : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
  let Ξ : ℝ×ℝ→B := f∘Prod.snd
  let O' := (Prod.snd : ℝ×ℝ→ℝ) ⁻¹' O
  have O'o : IsOpen O' := Oo.preimage continuous_snd
  have inv (θ r : ℝ) (R : r∈J) : (θ,r)∈O' := cont R
  have sdiff : ContMDiff 𝓘(ℝ,ℝ×ℝ) RModel 1 (Prod.snd : ℝ×ℝ→ℝ) :=
    contDiff_snd.contMDiff
  have XiS : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) CutModel 1 Ξ O' :=
    S.comp sdiff.contMDiffOn (fun _ Z=>Z)
  have jRead (θ r : ℝ) (R : r∈J) :
      let Γ : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (θ,r)
      Γ (0,1)=W r := by
    intro Γ
    have a : MDifferentiableAt RModel CutModel f r :=
      (S.contMDiffAt (Oo.mem_nhds (cont R))).mdifferentiableAt (by simp)
    have jd : mfderiv 𝓘(ℝ,ℝ×ℝ) RModel (Prod.snd : ℝ×ℝ→ℝ) (θ,r) (0,1)=(1:ℝ) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ Prod.snd (θ,r) (0,1)=(1:ℝ)
      rw [show (Prod.snd : ℝ×ℝ→ℝ)=(ContinuousLinearMap.snd ℝ ℝ ℝ : (ℝ×ℝ)→ℝ) from rfl,
        ContinuousLinearMap.fderiv]
      rfl
    unfold Γ Ξ
    rw [mfderiv_comp (θ,r) (show MDifferentiableAt RModel CutModel f ((θ,r) : ℝ×ℝ).2 from a)
      (sdiff.contMDiffAt.mdifferentiableAt (by simp))]
    change mfderiv RModel CutModel f r
      (mfderiv 𝓘(ℝ,ℝ×ℝ) RModel (Prod.snd : ℝ×ℝ→ℝ) (θ,r) (0,1))=W r
    rw [jd]
  have prices (θ r : ℝ) (R : r∈J) :
      let x := Ξ (θ,r)
      let Γ : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv 𝓘(ℝ,ℝ×ℝ) CutModel Ξ (θ,r)
      let V := (-(0:ℝ)) • Γ (1,0)
      let W' := Γ (0,1)
      filledADMShiftPair (A x) (h x) (Z x) 1 (1,V) (1,V)≤ -δ ∧
      |h x (V+Z x) W'+h x W' (V+Z x)|≤M ∧ h x W' W'≤M := by
    intro x Γ V W'
    have v0 : V=0 := by simp [V]
    have e : W'=W r := jRead θ r R
    change filledADMShiftPair (A (f r)) (h (f r)) (Z (f r)) 1 (1,V) (1,V)≤ -δ ∧
      |h (f r) (V+Z (f r)) W'+h (f r) W' (V+Z (f r))|≤M ∧ h (f r) W' W'≤M
    rw [v0,e,zero_add]
    refine ⟨?_,?_,?_⟩
    · change L r≤ -δ
      exact (best R).trans_eq (neg_neg _).symm
    · change |C r|≤M
      exact (maxc R).trans (le_max_left _ _)
    · change D r≤M
      exact (maxd R).trans (le_max_right _ _)
  let k := 1+2*M/δ
  obtain ⟨k0,travel⟩ := c30rLead14_radius_dependent_shift_uses_the_same_scale_invariant_clock_for_all_rays
    A h Z Ξ O' O'o inv XiS (fun _=>0) continuous_const δ M δ0 M0 prices
  obtain ⟨_,go⟩ := travel 0 1 r₀ r₁
  obtain ⟨_,back⟩ := travel 1 0 r₁ r₀
  refine ⟨k,k0,?_,?_⟩
  · simpa only [Ξ,Function.comp_apply,zero_add] using (go 0 0).1
  · simpa only [Ξ,Function.comp_apply,zero_add] using (back 0 0).1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_one_true_signed_outer_join_line_pays_both_cross_copy_paths
