import integration_tod3.RecoveryActualOuterFibreSeed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas

/-! An actual homeomorphism off the genuine finite inner limit set
of the development. Compactness of the original central truncation
produces the threshold for the far-fibre test, rather than taking
any preimage condition as an assumption. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Topology
open scoped Topology
noncomputable section

theorem actual_recovery_cartesian_rank : 1<Module.rank ℝ SpaceModel := by
  rw [←Module.finrank_eq_rank]
  norm_num [finrank_euclideanSpace]

def actualWrittenOuterTail {M : Type*} (outer : SpaceModel→M) (R : ℝ) (n : ℕ) : Set M :=
  outer '' {x : SpaceModel | R+n<‖x‖}

theorem actual_recovery_written_outer_antitone {M : Type*} (outer : SpaceModel→M) (R : ℝ) :
    Antitone (actualWrittenOuterTail outer R) := by
  intro n m h y
  rintro ⟨x,hx,rfl⟩
  refine ⟨x,?_ ,rfl⟩
  have E : (n:ℝ)≤m := Nat.cast_le.mpr h
  change R+(m:ℝ)<‖x‖ at hx
  change R+(n:ℝ)<‖x‖
  linarith only [E,hx]

theorem actual_recovery_cut_is_local_homeomorph {M : Type*} [TopologicalSpace M]
    {ι : Type*} [Fintype ι] (Y : M→SpaceModel) (P : ι→SpaceModel)
    (L : IsLocalHomeomorph Y) :
    IsLocalHomeomorph (cutDevelopment Y P) := by
  have U : IsOpen (EndAvoid P) := (finite_range P).isClosed.isOpen_compl
  have A := U.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have B := (U.preimage L.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have K : IsLocalHomeomorph ((Subtype.val : EndAvoid P→SpaceModel) ∘ cutDevelopment Y P) := L.comp B
  exact K.of_comp A ((L.continuous.comp continuous_subtype_val).subtype_mk _)

theorem actual_recovery_restricted_seed_of_far_fibre {M : Type*} {ι : Type*}
    (Y : M→SpaceModel) (P : ι→SpaceModel) (a : SpaceModel)
    (no : a∉Set.range P) (one : oneActualFibre Y a) :
    oneActualFibre (cutDevelopment Y P) ⟨a,no⟩ := by
  constructor
  · obtain ⟨⟨x,hx⟩⟩ := one.1
    have ok : Y x∉Set.range P := hx.symm ▸ no
    exact ⟨⟨⟨x,ok⟩,Subtype.ext hx⟩⟩
  · constructor
    intro x y
    have xh : Y x.val.val=a := congrArg Subtype.val x.prop
    have yh : Y y.val.val=a := congrArg Subtype.val y.prop
    have e := congrArg Subtype.val (one.2.elim (⟨x.val.val,xh⟩ : Y ⁻¹' {a}) ⟨y.val.val,yh⟩)
    exact Subtype.ext (Subtype.ext e)

theorem actual_recovery_cut_homeomorph_from_real_ends
    {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*} [Fintype ι]
    (Y : M→SpaceModel) (L : IsLocalHomeomorph Y) (P : ι→SpaceModel)
    (T : ι→ℕ→Set M) (td : ∀ i,Antitone (T i))
    (lim : ∀ i V,V∈𝓝 (P i)→∃ n,∀ y∈T i n,Y y∈V)
    (outer : SpaceModel→M) (A : SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R B : ℝ) (B0 : 0≤B)
    (core : ∀ n,IsCompact ((⋃ i,T i n) ∪ actualWrittenOuterTail outer R n)ᶜ)
    (err : ∀ x,R<‖x‖→‖Y (outer x)-A x‖≤B)
    (df : ∀ x,R<‖x‖→DifferentiableAt ℝ (Y ∘ outer) x)
    (dlim : ∀ x,R<‖x‖→‖fderiv ℝ (Y ∘ outer) x-A.toContinuousLinearEquiv.toContinuousLinearMap‖≤(1/2:ℝ)) :
    ∃ E : EndRestricted Y P ≃ₜ EndAvoid P,∀ x,E x=cutDevelopment Y P x := by
  classical
  let O := actualWrittenOuterTail outer R
  have od : Antitone O := actual_recovery_written_outer_antitone outer R
  have op : IsOpen (EndAvoid P) := (finite_range P).isClosed.isOpen_compl
  let _ : LocallyCompactSpace (EndAvoid P) := op.locallyCompactSpace
  have pc : IsPathConnected (EndAvoid P) :=
    (finite_range P).countable.isPathConnected_compl_of_one_lt_rank actual_recovery_cartesian_rank
  let _ : PreconnectedSpace (EndAvoid P) := Subtype.preconnectedSpace pc.isConnected.isPreconnected
  have Yc := L.continuous
  have G (K : Set SpaceModel) (hK : IsCompact K) : ∃ n,∀ y∈O n,Y y∉K := by
    obtain ⟨c,hc⟩ := hK.isBounded.exists_norm_le
    obtain ⟨n,hn⟩ := exists_nat_gt (c+B-R)
    refine ⟨n,?_⟩
    rintro y ⟨x,hx,rfl⟩ h
    have hx' : R+(n:ℝ)<‖x‖ := hx
    have hR := (le_add_of_nonneg_right (Nat.cast_nonneg n) : R≤R+(n:ℝ)).trans_lt hx'
    have e := err x hR
    have tri := norm_sub_le (Y (outer x)) (Y (outer x)-A x)
    rw [sub_sub_cancel,A.norm_map] at tri
    linarith only [hc (Y (outer x)) h,hn,hx',e,tri]
  obtain ⟨c,hc⟩ := (finite_range P).isCompact.isBounded.exists_norm_le
  choose n H using fun i=>lim i (ball (P i) 1) (ball_mem_nhds (P i) zero_lt_one)
  let N := Finset.univ.sup n
  let K₀ := ((⋃ i,T i N)∪O N)ᶜ
  obtain ⟨k,hk⟩ := ((core N).image Yc).isBounded.exists_norm_le
  let Q := max (R+B) (max (c+1) k)
  have past (y : M) (hy : Q<‖Y y‖) : ∃ x,R<‖x‖ ∧ y=outer x := by
    by_cases r : y∈O N
    · obtain ⟨x,hx,e⟩ := r
      have hx' : R+(N:ℝ)<‖x‖ := hx
      exact ⟨x,(le_add_of_nonneg_right (Nat.cast_nonneg N) : R≤R+(N:ℝ)).trans_lt hx',e.symm⟩
    by_cases p : y∈⋃ i,T i N
    · obtain ⟨i,hi⟩ := mem_iUnion.mp p
      have le : n i≤N := Finset.le_sup (f:=n) (Finset.mem_univ i)
      have near := H i y (td i le hi)
      have dist : ‖Y y-P i‖<1 := by simpa only [mem_ball,dist_eq_norm] using near
      have tri := norm_sub_le (Y y-P i) (-P i)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tri
      have bp := hc (P i) ⟨i,rfl⟩
      have D : c+1≤Q := (le_max_left _ _).trans (le_max_right _ _)
      linarith only [tri,bp,dist,D,hy]
    · have e : y∈K₀ := fun h=>h.elim p r
      have u : ‖Y y‖≤k := hk (Y y) ⟨y,e,rfl⟩
      have q : k≤Q := (le_max_right _ _).trans (le_max_right _ _)
      exact False.elim ((q.trans_lt hy).not_ge u)
  obtain ⟨a,ha,one⟩ := actual_developing_has_one_far_physical_fibre Y outer A R B Q
    B0 (le_max_left _ _) past err df dlim
  have no : a∉range P := fun h=>((show c≤Q by
    have q : c+1≤Q := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [q]).trans_lt ha).not_ge (hc a h)
  have cut := actual_recovery_cut_is_local_homeomorph Y P L
  have bij := actual_end_cut_development_bijective Y Yc P T O td od core lim G cut
    (actual_recovery_restricted_seed_of_far_fibre Y P a no one)
  exact ⟨(Equiv.ofBijective _ bij).toHomeomorphOfContinuousOpen cut.continuous cut.isOpenMap, fun _=>rfl⟩

#print axioms actual_recovery_cartesian_rank
#print axioms actual_recovery_cut_is_local_homeomorph
#print axioms actual_recovery_restricted_seed_of_far_fibre
#print axioms actual_recovery_cut_homeomorph_from_real_ends
end
end EMClassification.Tod3.Recovery
