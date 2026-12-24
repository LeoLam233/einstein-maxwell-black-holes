import TOD4_S1_ACTUAL_CLOSED_ARC_NO_REVERSE_SIDE_AT_CONTINUOUS_JOINS
import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2
import TOD4_GRAPH_APPENDIX_DENSE_SAME_DIRECTIONAL_LIMIT_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

theorem actualGraph_positive_true_vertical_root_has_oriented_one_sided_signs
    (f : ℝ→ℝ) (t d : ℝ) (zero : f t=0) (pos : 0<d) (D : HasDerivAt f d t) :
    (∀ᶠ q in 𝓝[<] t,f q<0) ∧ (∀ᶠ q in 𝓝[>] t,0<f q) := by
  have N := (hasDerivAt_iff_tendsto_slope.mp D).eventually (Ioi_mem_nhds pos)
  have L : 𝓝[<] t≤𝓝[≠] t := nhdsWithin_mono _ (fun _ h=>ne_of_lt h)
  have R : 𝓝[>] t≤𝓝[≠] t := nhdsWithin_mono _ (fun _ h=>ne_of_gt h)
  constructor
  · filter_upwards [N.filter_mono L,(self_mem_nhdsWithin : ∀ᶠ q in 𝓝[<] t,q<t)] with q P Q
    have A := mul_neg_of_pos_of_neg P (sub_neg.mpr Q)
    rwa [slope_def_field,div_mul_cancel₀ _ (sub_ne_zero.mpr Q.ne),zero,sub_zero] at A
  · filter_upwards [N.filter_mono R,(self_mem_nhdsWithin : ∀ᶠ q in 𝓝[>] t,t<q)] with q P Q
    have A := mul_pos P (sub_pos.mpr Q)
    rwa [slope_def_field,div_mul_cancel₀ _ (sub_ne_zero.mpr Q.ne'),zero,sub_zero] at A

/-- For the same stationary height read along a corotating line,
all graph contacts can be checked by the true vertical derivative
there. No monotonicity is asserted for a graph conormal off its graph. -/
theorem actualGraph_bounded_stationary_height_meets_each_true_corotating_line_once
    {E : Type*} (u : E→ℝ) (j : ℝ→E) (B : ℝ) (B0 : 0≤B)
    (Uc : ContinuousOn (u ∘ j) (Icc (-(B+1)) (B+1)))
    (bound : ∀ t∈Icc (-(B+1)) (B+1),|u (j t)|≤B)
    (vert : ∀ t∈Ioo (-(B+1)) (B+1),t=u (j t) →
      ∃ d>0,HasDerivAt (fun s=>s-u (j s)) d t) :
    ∃! t : ℝ,t∈Ioo (-(B+1)) (B+1) ∧ t=u (j t) := by
  let a := -(B+1)
  let b := B+1
  let f := fun t=>t-u (j t)
  have ab : a<b := by dsimp [a,b];linarith only [B0]
  have C : ContinuousOn f (Icc a b) := continuousOn_id.sub Uc
  have fa : f a<0 := by
    have S := (abs_le.mp (bound a ⟨le_rfl,ab.le⟩)).1
    change -(B+1)-u (j a)<0
    linarith only [S]
  have fb : 0<f b := by
    have S := (abs_le.mp (bound b ⟨ab.le,le_rfl⟩)).2
    change 0<B+1-u (j b)
    linarith only [S]
  obtain ⟨t,T,Z⟩ := intermediate_value_Icc ab.le C ⟨fa.le,fb.le⟩
  have Ti : t∈Ioo a b := ⟨lt_of_le_of_ne T.1 (fun H=>fa.ne (H ▸ Z)),
    lt_of_le_of_ne T.2 (fun H=>fb.ne' (H ▸ Z))⟩
  have sgn (t : ℝ) (T : t∈Ioo a b) (Z : f t=0) :=
    let ⟨d,P,D⟩ := vert t T (sub_eq_zero.mp Z)
    actualGraph_positive_true_vertical_root_has_oriented_one_sided_signs f t d Z P D
  have once (s t : ℝ) (S : s∈Ioo a b) (T : t∈Ioo a b) (Zs : f s=0) (Zt : f t=0)
      (st : s<t) : False := by
    let P := Iio (0:ℝ)
    let F := Ioi (0:ℝ)
    let G := ({0} : Set ℝ)
    have part : P∪F∪G=univ := by
      apply eq_univ_of_forall
      intro y
      rcases lt_trichotomy y 0 with U|U|U
      · exact Or.inl (Or.inl U)
      · exact Or.inr (mem_singleton_iff.mpr U)
      · exact Or.inl (Or.inr U)
    have PF : Disjoint P F := Set.disjoint_left.mpr (fun y A B=>(show y<0 from A).not_gt (show 0<y from B))
    have qt : ∀ᶠ q in 𝓝[>] s,q<t :=
      (show ∀ᶠ q in 𝓝 s,q<t from Iio_mem_nhds st).filter_mono nhdsWithin_le_nhds
    have sq : ∀ᶠ q in 𝓝[>] s,s<q := self_mem_nhdsWithin
    obtain ⟨c,FC,sc,ct⟩ := ((sgn s S Zs).2.and (sq.and qt)).exists
    have inc : Icc c t⊆Icc a b := fun _ V=>⟨(S.1.trans sc).le.trans V.1,V.2.trans T.2.le⟩
    have Ft : f t∈F := actualS1_closed_arc_cannot_leave_original_future_open_side P F G
      isOpen_Iio isOpen_Ioi PF part f c t ct.le (C.mono inc)
      (fun q Q _ Zq=>((sgn q ⟨(S.1.trans sc).trans_le Q.1,Q.2.trans_lt T.2⟩
        (mem_singleton_iff.mp Zq)).1).mono (fun _ M _=>M)) FC
    exact (show 0<f t from Ft).ne' Zt
  refine ⟨t,⟨Ti,sub_eq_zero.mp Z⟩,fun s S=>?_⟩
  rcases lt_trichotomy s t with H|H|H
  · exact (once s t S.1 Ti (sub_eq_zero.mpr S.2) Z H).elim
  · exact H
  · exact (once t s Ti S.1 Z (sub_eq_zero.mpr S.2) H).elim

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_positive_true_vertical_root_has_oriented_one_sided_signs
#print axioms EMClassification.Tod4.actualGraph_bounded_stationary_height_meets_each_true_corotating_line_once
