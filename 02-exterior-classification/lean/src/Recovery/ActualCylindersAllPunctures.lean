import integration_tod3.RecoveryActualPhysicalPunctures
import integration_tod3.RecoveryActualCutAvoidsCenters

/-! Original labeled cylindrical ends, not abstract puncture data.
The genuine end embeddings and height functions produce the cuts,
the tail closures and the full, rather than restricted, development. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Topology
open scoped Topology
noncomputable section

def actualRecoveryTail {M Ω : Type*} (cyl : ℝ×Ω→M) (s : ℝ) : Set M :=
  cyl '' (Ioi s ×ˢ (univ : Set Ω))

def actualRecoveryTransverseCut {M Ω : Type*} (cyl : ℝ×Ω→M) (s : ℝ) : Set M :=
  cyl '' ({s} ×ˢ (univ : Set Ω))

theorem actual_recovery_development_cylinder_global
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
    (sep : ∀ i j,i≠j→∀ s t,s≥start i→t≥start j→
      Disjoint (actualRecoveryTail (cyl i) s) (actualRecoveryTail (cyl j) t))
    (tailLimit : ∀ i V,V∈𝓝 (P i)→∃ S,∀ s≥S,∀ z,Y (cyl i (s,z))∈V) :
    Function.Injective P ∧
      ∃ F : M ≃ₜ EndAvoid P,∀ x,(F x).val=Y x := by
  classical
  let T := fun i s=>actualRecoveryTail (cyl i) s
  let K := fun i s=>actualRecoveryTransverseCut (cyl i) s
  let C := fun i s=>(T i s∪K i s)ᶜ
  have Kc (i : ι) (s : ℝ) (sh : start i≤s) : IsCompact (K i s) := by
    apply (isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    apply (cont i).mono
    rintro ⟨t,z⟩ ⟨h,_⟩
    exact ⟨show t∈Ici (start i) from (show t=s from h).symm ▸ sh,trivial⟩
  have dis (i : ι) (s : ℝ) : Disjoint (T i s) (C i s) :=
    Set.disjoint_left.mpr (fun _ hy hc=>hc (Or.inl hy))
  have cover (i : ι) (s : ℝ) : univ⊆K i s∪(T i s∪C i s) := by
    intro x _
    by_cases hx : x∈T i s ∪ K i s
    · exact hx.elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inl h)
    · exact Or.inr (Or.inr hx)
  have cl (i : ι) (s : ℝ) : P i∈closure (Y '' T i s) := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨S,hs⟩ := tailLimit i (ball (P i) r) (ball_mem_nhds (P i) hr)
    let t := max S (s+1)
    let z := Classical.choice (inferInstance : Nonempty Ω)
    have ts : s<t := by have h := le_max_right S (s+1); unfold t; linarith only [h]
    refine ⟨Y (cyl i (t,z)),⟨cyl i (t,z),⟨(t,z),⟨ts,trivial⟩,rfl⟩,rfl⟩,?_⟩
    have hv := hs t (le_max_left S (s+1)) z
    rwa [mem_ball,dist_comm] at hv
  have chooseCut (i : ι) (S : ℝ) (hS : start i≤S) :
      ∃ s>S,∀ y∈K i s,Y y∉range P := by
    have sub : Icc S (S+1) ×ˢ (univ : Set Ω)⊆Ici (start i) ×ˢ univ :=
      fun p hp=>⟨hS.trans hp.1.1,hp.2⟩
    obtain ⟨s,hs,good⟩ := actual_choose_cut_beyond_avoiding_center_preimages Y L (range P)
      (finite_range P) (cyl i) (height i) S ((cont i).mono sub)
      (fun t h z=>ht i t (hS.trans h.1) z)
    refine ⟨s,hs.1,?_⟩
    rintro y ⟨⟨t,z⟩,⟨he,_⟩,rfl⟩
    rw [show t=s from he]
    exact good z
  have isolate (i : ι) (s : ℝ) (hs : start i≤s) (kg : ∀ y∈K i s,Y y∉range P) :
      ∃ r>0,actualPuncturedBall (P i) r⊆EndAvoid P ∧
        Y ⁻¹' actualPuncturedBall (P i) r⊆T i s := by
    apply actual_recovery_punctured_ball_isolates_real_tail Y L P E reads (P i) ⟨i,rfl⟩
      (T i s) (C i s) (K i s) (tailOpen i s hs) (sideOpen i s hs) (dis i s) (cover i s)
      (Kc i s hs) _ (cl i s)
    rintro ⟨y,yk,e⟩
    exact kg y yk ⟨i,e.symm⟩
  choose ss hss good using fun i=>chooseCut i (start i) le_rfl
  have inj : Function.Injective P := actual_recovery_distinct_inner_points_of_real_cuts Y P E reads
    (fun i=>T i (ss i)) (fun i j e=>sep i j e _ _ (hss i).le (hss j).le)
    (fun i=>isolate i _ (hss i).le (good i))
  have no (x : M) : Y x∉range P := by
    rintro ⟨i,e⟩
    let S := max (start i) (height i x+1)
    obtain ⟨s,hs,g⟩ := chooseCut i S (le_max_left _ _)
    have js : start i≤s := (le_max_left _ _).trans hs.le
    have hc : x∈C i s := by
      intro q
      have small : height i x<s := by
        have u := le_max_right (start i) (height i x+1)
        unfold S at hs
        linarith only [u,hs]
      rcases q with tx | kx
      · obtain ⟨⟨t,z⟩,⟨h,_⟩,hx⟩ := tx
        have en := ht i t (js.trans (show s<t from h).le) z
        rw [hx] at en
        linarith only [small,show s<t from h,en]
      · obtain ⟨⟨t,z⟩,⟨h,_⟩,hx⟩ := kx
        have eq : t=s := h
        have en := ht i t (eq.symm ▸ js) z
        rw [hx,eq] at en
        exact small.ne en
    obtain ⟨r,r0,_,R⟩ := isolate i s js g
    exact (actual_recovery_no_interior_puncture_preimage Y L P x i (T i s) (C i s)
      (sideOpen i s js) hc (dis i s) r r0 R) e.symm
  have eq : EndRestricted Y P=univ := Set.eq_univ_of_forall no
  let J : M ≃ₜ EndRestricted Y P := (Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr eq.symm)
  refine ⟨inj,J.trans E,?_⟩
  intro x
  have h := congrArg Subtype.val (reads (J x))
  exact h

#print axioms actual_recovery_development_cylinder_global
end
end EMClassification.Tod3.Recovery
