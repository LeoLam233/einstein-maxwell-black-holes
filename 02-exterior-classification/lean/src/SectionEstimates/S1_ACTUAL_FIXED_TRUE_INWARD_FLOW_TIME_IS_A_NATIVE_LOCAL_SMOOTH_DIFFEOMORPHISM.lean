import TOD4_TOD5_S1_ACTUAL_TRUE_LOCAL_INWARD_FLOW_HAS_ITS_OWN_SMOOTH_SIGNED_INVERSE_NEAR_ZERO_R2

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Below the common actual local time, the forward flow map
has as its literal inverse the negative clock of the same flow
on true open rooms. Both maps are smooth on their exact domains,
and every compact subset remains in both appropriate rooms for
all sufficiently small signed times. -/
theorem actualS1_true_fixed_time_inward_motion_gives_native_smooth_forward_and_backward_maps
    (F : SpaceTimeModel→SpaceTimeModel) (FS : ContDiff ℝ ∞ F) (q : SpaceTimeModel) :
    ∃ (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (O : Set SpaceTimeModel) (ε : ℝ),
      IsOpen O∧q∈O∧0<ε∧
      ContDiffOn ℝ ∞ Φ (O×ˢIoo (-ε) ε)∧
      (∀ x∈O,Φ (x,0)=x)∧
      (∀ x∈O,∀ t∈Ioo (-ε) ε,HasDerivAt (fun s=>Φ (x,s)) (F (Φ (x,t))) t) ∧
      (∀ (t : ℝ),t∈Ioo (-ε) ε→
        ∃ e : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel,
          e.source=O∩(fun x=>Φ (x,t)) ⁻¹' O ∧
          e.target=O∩(fun x=>Φ (x,-t)) ⁻¹' O ∧
          (∀ x,e x=Φ (x,t)) ∧ (∀ y,e.symm y=Φ (y,-t)) ∧
          ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target) ∧
      ∀ K : Set SpaceTimeModel,IsCompact K→K⊆O→
        ∃ δ>0,δ≤ε∧∀ x∈K,∀ t∈Icc (-δ) δ,Φ (x,t)∈O := by
  obtain ⟨Φ,O,ε,Oo,qO,ε0,FS,Z,D,R⟩ :=
    actualS1_smooth_inward_motion_has_its_own_true_smooth_signed_reverse_box F FS q
  have S (t : ℝ) (T : t∈Ioo (-ε) ε) : ContDiffOn ℝ ∞ (fun x=>Φ (x,t)) O :=
    FS.comp (contDiff_id.contDiffOn.prodMk contDiffOn_const) (fun x X=>⟨X,T⟩)
  refine ⟨Φ,O,ε,Oo,qO,ε0,FS,Z,D,?_,?_⟩
  · intro t T
    let f (x : SpaceTimeModel) := Φ (x,t)
    let g (x : SpaceTimeModel) := Φ (x,-t)
    let A := O∩f ⁻¹' O
    let B := O∩g ⁻¹' O
    have T' : -t∈Ioo (-ε) ε := ⟨by linarith only [T.2],by linarith only [T.1]⟩
    have Af : IsOpen A := (S t T).continuousOn.isOpen_inter_preimage Oo Oo
    have Bg : IsOpen B := (S (-t) T').continuousOn.isOpen_inter_preimage Oo Oo
    have left (x : SpaceTimeModel) (X : x∈A) : g (f x)=x := R x X.1 t T X.2
    have right (x : SpaceTimeModel) (X : x∈B) : f (g x)=x := by
      have E := R x X.1 (-t) T' X.2
      rwa [neg_neg] at E
    let e : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel :=
      { toFun := f
        invFun := g
        source := A
        target := B
        map_source' := fun x X=>⟨X.2,by change g (f x)∈O; rw [left x X]; exact X.1⟩
        map_target' := fun x X=>⟨X.2,by change f (g x)∈O; rw [right x X]; exact X.1⟩
        left_inv' := left
        right_inv' := right
        open_source := Af
        open_target := Bg
        continuousOn_toFun := (S t T).continuousOn.mono inter_subset_left
        continuousOn_invFun := (S (-t) T').continuousOn.mono inter_subset_left }
    exact ⟨e,rfl,rfl,fun _=>rfl,fun _=>rfl,(S t T).mono inter_subset_left,(S (-t) T').mono inter_subset_left⟩
  · intro K Kc KO
    let D := (O×ˢIoo (-ε) ε)∩Φ ⁻¹' O
    have Do : IsOpen D := FS.continuousOn.isOpen_inter_preimage (Oo.prod isOpen_Ioo) Oo
    have inc : K×ˢ({(0:ℝ)} : Set ℝ)⊆D := by
      rintro ⟨x,t⟩ ⟨X,T⟩
      rcases mem_singleton_iff.mp T with rfl
      refine ⟨⟨KO X,neg_lt_zero.mpr ε0,ε0⟩,?_⟩
      change Φ (x,0)∈O
      rw [Z x (KO X)]
      exact KO X
    obtain ⟨A,B,_,Bo,KA,zB,AB⟩ := generalized_tube_lemma Kc isCompact_singleton Do inc
    obtain ⟨d,d0,E⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Bo.mem_nhds (zB (mem_singleton _)))
    let δ := min d ε
    refine ⟨δ,lt_min d0 ε0,min_le_right _ _,fun x X t T=>?_⟩
    have T' : t∈closedBall (0:ℝ) d := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      have b : δ≤d := min_le_left _ _
      exact ⟨(neg_le_neg b).trans T.1,T.2.trans b⟩
    exact (AB ⟨KA X,E T'⟩).2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_fixed_time_inward_motion_gives_native_smooth_forward_and_backward_maps
