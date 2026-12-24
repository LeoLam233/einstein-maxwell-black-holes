import integration_tod3.RecoveryActualCylindersAllPunctures
import integration_tod3.RecoveryActualConformalFlux

/-! The developed potential is the reciprocal of the actual lapse.
The isolation of a genuine cylindrical tail must be used in the
reverse direction: every point near the puncture comes from that
tail. The far bound similarly uses the exact original outer mark. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric
open scoped Topology
noncomputable section

theorem actual_recovery_small_punctured_ball_at_any_physical_depth
    {M Ω ι : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [Fintype ι]
    (Y : M→SpaceModel) (L : IsLocalHomeomorph Y) (P : ι→SpaceModel)
    (E : EndRestricted Y P ≃ₜ EndAvoid P)
    (reads : ∀ x,E x=cutDevelopment Y P x)
    (cyl : ι→ℝ×Ω→M) (height : ι→M→ℝ) (start : ι→ℝ)
    (cont : ∀ i,ContinuousOn (cyl i) (Ici (start i) ×ˢ (univ : Set Ω)))
    (ht : ∀ i s,s≥start i→∀ z,height i (cyl i (s,z))=s)
    (tailOpen : ∀ i s,s≥start i→IsOpen (actualRecoveryTail (cyl i) s))
    (sideOpen : ∀ i s,s≥start i→IsOpen
      (actualRecoveryTail (cyl i) s ∪ actualRecoveryTransverseCut (cyl i) s)ᶜ)
    (tailLimit : ∀ i V,V∈𝓝 (P i)→∃ S,∀ s≥S,∀ z,Y (cyl i (s,z))∈V)
    (i : ι) (S : ℝ) :
    ∃ r > 0,actualPuncturedBall (P i) r⊆EndAvoid P ∧
      Y ⁻¹' actualPuncturedBall (P i) r⊆actualRecoveryTail (cyl i) S := by
  let a := max S (start i)
  obtain ⟨s,hs,good⟩ := actual_choose_cut_beyond_avoiding_center_preimages
    Y L (range P) (finite_range P) (cyl i) (height i) a
    ((cont i).mono (fun p hp=>⟨(le_max_right S (start i)).trans hp.1.1,hp.2⟩))
    (fun l hl z=>ht i l ((le_max_right S (start i)).trans hl.1) z)
  have hS : S≤s := (le_max_left _ _).trans hs.1.le
  have hst : start i≤s := (le_max_right _ _).trans hs.1.le
  let T := actualRecoveryTail (cyl i) s
  let K := actualRecoveryTransverseCut (cyl i) s
  let C := (T∪K)ᶜ
  have Kc : IsCompact K := (isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    ((cont i).mono (fun p hp=>⟨(show p.1=s from hp.1).symm ▸ hst,hp.2⟩))
  have no : P i∉Y '' K := by
    rintro ⟨x,⟨⟨t,z⟩,⟨he,_⟩,rfl⟩,hy⟩
    have et : t=s := he
    rw [et] at hy
    exact good z ⟨i,hy.symm⟩
  have cl : P i∈closure (Y '' T) := by
    apply Metric.mem_closure_iff.mpr
    intro ε e0
    obtain ⟨S',H⟩ := tailLimit i (ball (P i) ε) (ball_mem_nhds (P i) e0)
    let t := max S' (s+1)
    let z := Classical.choice (inferInstance : Nonempty Ω)
    have st : s<t := lt_of_lt_of_le (by linarith : s<s+1) (le_max_right S' (s+1))
    have near := H t (le_max_left S' (s+1)) z
    refine ⟨Y (cyl i (t,z)),⟨cyl i (t,z),⟨(t,z),⟨st,trivial⟩,rfl⟩,rfl⟩,?_⟩
    rwa [mem_ball,dist_comm] at near
  have cover : univ⊆K∪(T∪C) := by
    intro x _
    by_cases hx : x∈T∪K
    · exact hx.elim (fun t=>Or.inr (Or.inl t)) (fun k=>Or.inl k)
    · exact Or.inr (Or.inr hx)
  obtain ⟨r,r0,R,pre⟩ := actual_recovery_punctured_ball_isolates_real_tail Y L P E reads
    (P i) ⟨i,rfl⟩ T C K (tailOpen i s hst) (sideOpen i s hst)
    (disjoint_left.mpr (fun _ t c=>c (Or.inl t))) cover Kc no cl
  refine ⟨r,r0,R,pre.trans ?_⟩
  rintro x ⟨⟨t,z⟩,hz,rfl⟩
  exact ⟨(t,z),⟨hS.trans_lt hz.1,trivial⟩,rfl⟩

theorem actual_recovery_inverse_lapse_tends_to_infinity_at_puncture
    {M Ω ι : Type*} [TopologicalSpace M]
    (Y : M→SpaceModel) (P : ι→SpaceModel) (E : EndRestricted Y P ≃ₜ EndAvoid P)
    (reads : ∀ x,E x=cutDevelopment Y P x)
    (cyl : ι→ℝ×Ω→M)
    (isolate : ∀ i S,∃ r > 0,actualPuncturedBall (P i) r⊆EndAvoid P ∧
      Y ⁻¹' actualPuncturedBall (P i) r⊆actualRecoveryTail (cyl i) S)
    (N : M→ℝ) (N0 : ∀ x,0<N x) (V : SpaceModel→ℝ)
    (same : ∀ x,V (Y x)=(N x)⁻¹)
    (decays : ∀ i ε,0<ε→∃ S,∀ s≥S,∀ z,N (cyl i (s,z))<ε)
    (i : ι) :
    Tendsto V (𝓝[({P i}ᶜ : Set SpaceModel)] (P i)) atTop := by
  apply Filter.tendsto_atTop.2
  intro B
  let D := max B 1
  have D0 : 0<D := zero_lt_one.trans_le (le_max_right B 1)
  obtain ⟨S,hS⟩ := decays i D⁻¹ (inv_pos.mpr D0)
  obtain ⟨r,r0,rD,T⟩ := isolate i S
  have U : ∀ᶠ y in 𝓝[({P i}ᶜ : Set SpaceModel)] (P i),
      y∈actualPuncturedBall (P i) r := by
    change ball (P i) r∩({P i}ᶜ : Set SpaceModel)∈𝓝[({P i}ᶜ : Set SpaceModel)] (P i)
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ r0)) self_mem_nhdsWithin
  filter_upwards [U] with y hy
  let z : EndAvoid P := ⟨y,rD hy⟩
  let x : M := (E.symm z).val
  have e : Y x=y := by
    have K := reads (E.symm z)
    rw [E.apply_symm_apply] at K
    exact (congrArg Subtype.val K).symm
  have t : x∈actualRecoveryTail (cyl i) S := T (by change Y x∈actualPuncturedBall (P i) r; rwa [e])
  obtain ⟨⟨s,b⟩,hs,ex⟩ := t
  have n : N x<D⁻¹ := by rw [←ex]; exact hS s hs.1.le b
  have Q : D<(N x)⁻¹ := by
    have U₁ := (inv_lt_inv₀ (inv_pos.mpr D0) (N0 x)).mpr n
    rwa [inv_inv] at U₁
  rw [←e,same]
  exact (le_max_left _ _).trans Q.le

theorem actual_recovery_inverse_lapse_uniform_far_decay
    {M : Type*} (Y : M→SpaceModel) (outer : SpaceModel→M)
    (N : M→ℝ) (N0 : ∀ x,0<N x) (V : SpaceModel→ℝ)
    (same : ∀ x,V (Y x)=(N x)⁻¹)
    (R A : ℝ) (B : SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (far : ∃ Q,∀ x,Q<‖Y x‖→∃ y,R<‖y‖ ∧ x=outer y)
    (err : ∀ y,R<‖y‖→‖Y (outer y)-B y‖≤A)
    (grow : ∀ D,∃ S,∀ y,S≤‖y‖→D<N (outer y))
    (surj : ∃ Q,∀ y,Q<‖y‖→∃ x,Y x=y) :
    ∀ ε>0,∃ T,∀ y,T≤‖y‖→abs (V y)≤ε := by
  intro ε ep
  obtain ⟨Q,hQ⟩ := far
  obtain ⟨Q',hQ'⟩ := surj
  obtain ⟨S,hs⟩ := grow ε⁻¹
  let T := max (max Q Q') (A+S)+1
  refine ⟨T,?_⟩
  intro y hy
  have Yq : Q<‖y‖ := by
    have Ql : Q≤max (max Q Q') (A+S) := (le_max_left _ _).trans (le_max_left _ _)
    unfold T at hy; linarith only [Ql,hy]
  have Yq' : Q'<‖y‖ := by
    have Ql : Q'≤max (max Q Q') (A+S) := (le_max_right _ _).trans (le_max_left _ _)
    unfold T at hy; linarith only [Ql,hy]
  obtain ⟨x,ex⟩ := hQ' y Yq'
  have Xq : Q<‖Y x‖ := ex.symm ▸ Yq
  obtain ⟨z,zr,zx⟩ := hQ x Xq
  have E := err z zr
  rw [←zx,ex] at E
  have ex' : y=Y (outer z) := ex.symm.trans (congrArg Y zx)
  have tri := norm_sub_le (y-B z) (-(B z))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,B.norm_map] at tri
  have zS : S≤‖z‖ := by
    have q := le_max_right (max Q Q') (A+S)
    unfold T at hy
    linarith only [tri,E,q,hy]
  rw [ex',same,abs_of_pos (inv_pos.mpr (N0 (outer z)))]
  have e := (inv_lt_inv₀ (N0 (outer z)) (inv_pos.mpr ep)).mpr (hs z zS)
  rw [inv_inv] at e
  exact e.le

#print axioms actual_recovery_small_punctured_ball_at_any_physical_depth
#print axioms actual_recovery_inverse_lapse_tends_to_infinity_at_puncture
#print axioms actual_recovery_inverse_lapse_uniform_far_decay
end
end EMClassification.Tod3.Recovery
