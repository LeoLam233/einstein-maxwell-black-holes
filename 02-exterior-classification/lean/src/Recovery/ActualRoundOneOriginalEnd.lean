import integration_tod3.RecoveryActualRoundCompactStrips
import integration_tod3.RecoveryActualRoundGlobalProduct

/-! A single original labeled inner end in the round branch. A
connected real low annulus of the very same developing space cannot
meet two disjoint labeled end neighborhoods once it misses the
compact core and the distinguished end. This counts physical labels,
not merely components of a newly introduced model. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem actual_round_lower_developed_annulus_preconnected
    {M : Type*} [TopologicalSpace M] (Y : M→SpaceModel) (c : SpaceModel)
    (r₀ a : ℝ) (r0 : 0≤r₀)
    (E : M≃ₜ actualRecoveryRadialExterior c r₀)
    (same : ∀ x,(E x).val=Y x) :
    IsPreconnected {x : M|dist (Y x) c<a} := by
  let S := GraphUnitSphere
  let I := Ioo r₀ a
  let Z := fun u : S×I=>actualMPGreenSpherePoint c u.2.val u.1
  have Zc : Continuous Z := continuous_const.add
    ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))
  have exactR (u : S×I) : dist (Z u) c=u.2.val := by
    change dist (actualMPGreenSpherePoint c u.2.val u.1) c=u.2.val
    rw [actual_MP_sphere_ray_dist,abs_of_pos (r0.trans_lt u.2.property.1)]
  let f : S×I→M := fun u=>E.symm ⟨Z u,by
    change r₀<dist (Z u) c
    rw [exactR]
    exact u.2.property.1⟩
  have fc : Continuous f := E.symm.continuous.comp (Zc.subtype_mk _)
  have dim : 1<Module.rank ℝ SpaceModel := by
    have n : Module.finrank ℝ SpaceModel=3 := by simp [SpaceModel]
    rw [←Module.finrank_eq_rank,n]
    norm_num
  let _ : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim (0:SpaceModel) 1)
  let _ : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioo r₀ a).isPreconnected
  have read_f (u : S×I) : Y (f u)= Z u := by
    rw [←same]
    change (E (E.symm _)).val=_
    rw [E.apply_symm_apply]
  have R : range f={x : M|dist (Y x) c<a} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      change dist (Y (f u)) c<a
      rw [read_f,exactR]
      exact u.2.property.2
    · intro hx
      let r := dist (Y x) c
      have ri : r₀<r := by
        change r₀<dist (Y x) c
        rw [←same]
        exact (E x).property
      have p : 0<r := r0.trans_lt ri
      let q := r⁻¹ • (Y x-c)
      have sq : q∈GraphUnitSphere := by
        change dist q (0:SpaceModel)=1
        rw [dist_zero_right]
        unfold q
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
        rw [←dist_eq_norm]
        exact inv_mul_cancel₀ p.ne'
      let v : S×I := (⟨q,sq⟩,⟨r,ri,hx⟩)
      refine ⟨v,E.injective (Subtype.ext ?_)⟩
      rw [same,same,read_f]
      change c+r • (r⁻¹ • (Y x-c))=Y x
      rw [smul_smul,mul_inv_cancel₀ p.ne',one_smul]
      abel
  rw [←R]
  exact isPreconnected_range fc

set_option maxHeartbeats 850000 in
theorem actual_round_development_has_one_original_inner_label
    {M ι : Type*} [TopologicalSpace M] [Fintype ι] [Nonempty ι]
    (Y : M→SpaceModel) (c : SpaceModel) (d : ℝ) (d0 : 0≤d)
    (E : M≃ₜ actualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (same : ∀ x,(E x).val=Y x)
    (p N : M→ℝ) (pC : Continuous p) (NC : Continuous N)
    (p0 : ∀ x,0<p x) (N0 : ∀ x,0<N x) (inv : ∀ x,(p x)^2-(N x)^2=d^2)
    (realR : ∀ x,dist (Y x) c=actualRoundLapseRadius d (p x) (N x))
    (T : ι→ℕ→Set M) (O : ℕ→Set M)
    (td : ∀ i,Antitone (T i))
    (Topen : ∀ i n,IsOpen (T i n)) (Tnon : ∀ i n,(T i n).Nonempty)
    (Tdis : ∀ i j,i≠j→∀ n,Disjoint (T i n) (T j n))
    (core : ∀ n,IsCompact ((⋃ i,T i n)∪O n)ᶜ)
    (lim : ∀ i ε,0<ε→∃ n,∀ x∈T i n,N x<ε)
    (far : ∀ A : ℝ,∃ n,∀ x∈O n,A≤N x) :
    ∃! _i : ι, True := by
  classical
  let r₀ := actualRoundInnerRadius d
  let R := fun x : M=>actualRoundLapseRadius d (p x) (N x)
  let S := actualRoundLapseScale d
  have S0 : 0<S := actual_round_lapse_scale_positive d
  have P (x : M) := actual_round_lapse_two_side_price d (p x) (N x) d0 (p0 x) (N0 x) (inv x)
  have rc : Continuous R := (pC.add NC).div_const _
  obtain ⟨n,H⟩ := far ((r₀+1)*S)
  let K := ((⋃ i,T i n)∪O n)ᶜ
  have no (x : M) (hx : x∈O n) : r₀+1<R x :=
    ((le_div_iff₀ S0).mpr (H x hx)).trans_lt (P x).2.2
  have lower : ∃ a,r₀<a ∧ a≤r₀+1 ∧ ∀ x∈K,a≤R x := by
    rcases K.eq_empty_or_nonempty with Z|K0
    · refine ⟨r₀+1,by linarith,le_rfl,?_⟩
      intro x hx
      have f : x∈(∅ : Set M) := Z ▸ hx
      exact f.elim
    · obtain ⟨m,_,hm⟩ := (core n).exists_isMinOn (f:=R) K0 rc.continuousOn
      refine ⟨min (r₀+1) (R m),lt_min (by linarith) (P m).1,min_le_left ..,?_⟩
      intro x hx
      exact (min_le_right _ _).trans (hm hx)
  obtain ⟨a,a0,a1,Kmin⟩ := lower
  let L := {x : M|R x<a}
  have LR : L = {x : M|dist (Y x) c<a} := by
    ext x
    change R x<a ↔ dist (Y x) c<a
    rw [realR]
  have pc : IsPreconnected L := by
    rw [LR]
    exact actual_round_lower_developed_annulus_preconnected Y c r₀ a
      (actual_round_inner_radius_cases d d0).2.2 E same
  have cover : L⊆⋃ i,T i n := by
    intro x hx
    change R x<a at hx
    by_contra h
    have hO : x∉O n := fun Hx=>not_lt_of_ge ((a1.trans (no x Hx).le)) hx
    exact not_lt_of_ge (Kmin x (fun Hx=>Hx.elim h hO)) hx
  have meets (i : ι) : (L∩T i n).Nonempty := by
    have pos : 0<a-r₀ := sub_pos.mpr a0
    obtain ⟨k,hk⟩ := lim i ((a-r₀)*S/2) (by positivity)
    obtain ⟨x,hx⟩ := Tnon i (max n k)
    have X := hk x (td i (le_max_right _ _) hx)
    have small : 2*N x/S<a-r₀ := by
      apply (div_lt_iff₀ S0).mpr
      linarith only [X]
    refine ⟨x,?_,td i (le_max_left _ _) hx⟩
    have bd : R x-r₀<a-r₀ := (P x).2.1.trans_lt small
    change R x<a
    linarith only [bd]
  let i : ι := Classical.choice inferInstance
  refine ⟨i,trivial,fun j _=>?_⟩
  by_contra eq
  let V := ⋃ k : {s : ι//s≠i},T k.val n
  have vO : IsOpen V := isOpen_iUnion (fun k=>Topen k.val n)
  have dis : Disjoint (T i n) V := Set.disjoint_left.mpr (by
    intro z zi zv
    obtain ⟨k,zk⟩ := Set.mem_iUnion.mp zv
    exact Set.disjoint_left.mp (Tdis i k.val (Ne.symm k.property) n) zi zk)
  have Scover : L⊆T i n∪V := by
    intro x hx
    obtain ⟨k,Kx⟩ := Set.mem_iUnion.mp (cover hx)
    by_cases K : k=i
    · exact Or.inl (K ▸ Kx)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k,K⟩,Kx⟩)
  have VM : (L∩V).Nonempty := by
    obtain ⟨z,Lz,Tz⟩ := meets j
    exact ⟨z,Lz,Set.mem_iUnion.mpr ⟨⟨j,eq⟩,Tz⟩⟩
  obtain ⟨z,_,zi,zv⟩ := pc (T i n) V (Topen i n) vO Scover (meets i) VM
  exact Set.disjoint_left.mp dis zi zv

#print axioms actual_round_lower_developed_annulus_preconnected
#print axioms actual_round_development_has_one_original_inner_label
end
end EMClassification.Tod3.Recovery