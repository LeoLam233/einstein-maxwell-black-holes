import integration_tod3.RecoveryActualPuncturedBall
import integration_tod3.RecoveryDistinctPunctures

/-! Use a true compact separating section to isolate a puncture.
Every sufficiently small punctured-ball preimage lies in the
same genuine tail. This separates the inner points and rules out
any interior preimage of a puncture value. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Topology
open scoped Topology
noncomputable section

theorem actual_open_image_approaches_off_finite
    (F : Set SpaceModel) (Ff : F.Finite) (O : Set SpaceModel) (Oo : IsOpen O)
    (a : SpaceModel) (ac : a∈closure O) (r : ℝ) (r0 : 0<r) :
    ∃ y,y∈ball a r ∧ y∈O ∧ y∉F := by
  obtain ⟨q,hq,dq⟩ := Metric.mem_closure_iff.mp ac r r0
  have qB : q∈ball a r := by
    rw [mem_ball,dist_comm]; exact dq
  have hE : (ball a r∩O).Nonempty := ⟨q,qB,hq⟩
  obtain ⟨y,hy,hF⟩ := (Ff.countable.dense_compl ℝ).inter_open_nonempty _ (isOpen_ball.inter Oo) hE
  exact ⟨y,hy.1,hy.2,hF⟩

theorem actual_recovery_punctured_ball_isolates_real_tail
    {M : Type*} [TopologicalSpace M] {ι : Type*} [Fintype ι]
    (Y : M→SpaceModel) (L : IsLocalHomeomorph Y) (P : ι→SpaceModel)
    (E : EndRestricted Y P ≃ₜ EndAvoid P)
    (reads : ∀ x,E x=cutDevelopment Y P x)
    (a : SpaceModel) (ha : a∈range P)
    (T C K : Set M) (To : IsOpen T) (Co : IsOpen C)
    (disj : Disjoint T C) (cut : univ⊆K∪(T∪C)) (Kc : IsCompact K)
    (no : a∉Y '' K) (cl : a∈closure (Y '' T)) :
    ∃ r>0,actualPuncturedBall a r⊆EndAvoid P ∧
      Y ⁻¹' actualPuncturedBall a r⊆T := by
  let F := (Y '' K)∪(range P \ {a})
  have Fc : IsClosed F := (Kc.image L.continuous).isClosed.union
    (((finite_range P).subset sdiff_subset).isClosed)
  have af : a∉F := fun h=>h.elim no (fun e=>e.2 rfl)
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp (Fc.isOpen_compl.mem_nhds af)
  have sub : actualPuncturedBall a r⊆EndAvoid P := fun x hx h=>hr hx.1 (Or.inr ⟨h,hx.2⟩)
  have cover : Y ⁻¹' actualPuncturedBall a r ⊆ T∪C := by
    intro x hx
    rcases cut (mem_univ x) with h | h
    · exact False.elim ((hr hx.1) (Or.inl ⟨x,h,rfl⟩))
    · exact h
  obtain ⟨y,hby,hTy,hy⟩ := actual_open_image_approaches_off_finite (range P) (finite_range P)
    (Y '' T) (L.isOpenMap _ To) a cl r r0
  have hit : (actualPuncturedBall a r∩Y '' T).Nonempty :=
    ⟨y,⟨hby,fun eq=>hy (eq.symm ▸ ha)⟩,hTy⟩
  exact ⟨r,r0,sub,actual_developing_punctured_preimage_one_tail Y
    (actual_recovery_preimage_of_punctured_ball_is_preconnected Y P E reads a r r0 sub)
    To Co cover disj hit⟩

theorem actual_recovery_distinct_inner_points_of_real_cuts
    {M : Type*} [TopologicalSpace M] {ι : Type*}
    (Y : M→SpaceModel) (P : ι→SpaceModel)
    (E : EndRestricted Y P ≃ₜ EndAvoid P)
    (reads : ∀ x,E x=cutDevelopment Y P x)
    (T : ι→Set M) (different : Pairwise fun i j=>Disjoint (T i) (T j))
    (receipt : ∀ i,∃ r>0,actualPuncturedBall (P i) r⊆EndAvoid P ∧
      Y ⁻¹' actualPuncturedBall (P i) r⊆T i) :
    Function.Injective P := by
  intro i j eq
  by_contra h
  obtain ⟨r,r0,rb,rt⟩ := receipt i
  obtain ⟨s,s0,_sb,st⟩ := receipt j
  obtain ⟨y,hy,_⟩ := actual_punctured_ball_pathconnected (P i) (min r s) (lt_min r0 s0)
  have b₁ : y∈actualPuncturedBall (P i) r := ⟨ball_subset_ball (min_le_left _ _) hy.1,hy.2⟩
  have b₂ : y∈actualPuncturedBall (P j) s := eq ▸ ⟨ball_subset_ball (min_le_right _ _) hy.1,hy.2⟩
  let z : EndAvoid P := ⟨y,rb b₁⟩
  let x := (E.symm z).val
  have rd : Y x=y := by
    have H := reads (E.symm z)
    rw [E.apply_symm_apply] at H
    exact (congrArg Subtype.val H).symm
  have t₁ : x∈T i := by
    apply rt
    change Y x∈actualPuncturedBall (P i) r
    rwa [rd]
  have t₂ : x∈T j := by
    apply st
    change Y x∈actualPuncturedBall (P j) s
    rwa [rd]
  exact (Set.disjoint_left.mp (different h)) t₁ t₂


theorem actual_recovery_no_interior_puncture_preimage
    {M : Type*} [TopologicalSpace M] {ι : Type*} [Fintype ι]
    (Y : M→SpaceModel) (L : IsLocalHomeomorph Y) (P : ι→SpaceModel)
    (x : M) (i : ι) (T C : Set M) (Copen : IsOpen C) (xc : x∈C) (disj : Disjoint T C)
    (r : ℝ) (r0 : 0<r) (tail : Y ⁻¹' actualPuncturedBall (P i) r⊆T) :
    Y x≠P i := by
  intro hx
  have cl : P i∈closure (Y '' C) := subset_closure ⟨x,xc,hx⟩
  obtain ⟨q,qb,qc,qp⟩ := actual_open_image_approaches_off_finite
    (range P) (finite_range P) (Y '' C) (L.isOpenMap _ Copen) (P i) cl r r0
  obtain ⟨y,yc,ey⟩ := qc
  have yq : Y y∈actualPuncturedBall (P i) r := by
    rw [ey]
    exact ⟨qb,fun e=>qp ⟨i,e.symm⟩⟩
  exact (Set.disjoint_left.mp disj) (tail yq) yc

#print axioms actual_open_image_approaches_off_finite
#print axioms actual_recovery_punctured_ball_isolates_real_tail
#print axioms actual_recovery_distinct_inner_points_of_real_cuts
#print axioms actual_recovery_no_interior_puncture_preimage
end
end EMClassification.Tod3.Recovery
