import integration_tod3.RecoveryActualMPGreenRepresentation
import integration_tod3.RecoveryActualMPPotentialEnds
import integration_tod3.RecoveryActualPuncturedHomeomorphism
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_FINITE_POLE_HARMONICITY_R3

/-! Restore the exact published MP data without having specified its
masses or its pole potential. All physical lapse limits are measured
on the true original cylinders and the original outer section. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric Topology MPCenters
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem actual_recovery_univalent_development_recovers_restricted_sheet
    {B ι:Type*} [TopologicalSpace B] [Finite ι] (Y:B→SpaceModel) (P:ι→SpaceModel)
    (F:B≃ₜEndAvoid P) (read:∀q,(F q).val=Y q) :
    ∃E:EndRestricted Y P≃ₜEndAvoid P,∀x,E x=cutDevelopment Y P x := by
  have eq : EndRestricted Y P=univ :=
    eq_univ_of_forall fun x=>by change Y x∉range P;rw [←read];exact (F x).property
  let J : EndRestricted Y P≃ₜB := (Homeomorph.setCongr eq).trans (Homeomorph.Set.univ B)
  refine ⟨J.trans F,?_⟩
  intro x
  exact Subtype.ext (read x.val)

theorem actual_recovery_all_far_fibers_of_genuine_punctures_stay_on_outer_section
    {B ι:Type*} [TopologicalSpace B] [Fintype ι] (Y:B→SpaceModel) (yc:Continuous Y) (P:ι→SpaceModel)
    (T:ι→ℕ→Set B) (td:∀i,Antitone (T i))
    (close:∀i,∃n,∀y∈T i n,‖Y y-P i‖≤1)
    (outer:SpaceModel→B) (R:ℝ) (core:∀n,IsCompact ((⋃i,T i n)∪actualWrittenOuterTail outer R n)ᶜ) :
    ∃Q,∀x,Q<‖Y x‖→∃y,R<‖y‖ ∧ x=outer y := by
  classical
  choose n near using close
  let N:=Finset.univ.sup n
  obtain ⟨c,bp⟩ := (finite_range P).isCompact.isBounded.exists_norm_le
  obtain ⟨k,bk⟩ := ((core N).image yc).isBounded.exists_norm_le
  let Q:=max k (c+1)
  refine ⟨Q,?_⟩
  intro x hx
  by_cases h:x∈actualWrittenOuterTail outer R N
  · obtain ⟨y,hy,rfl⟩:=h
    exact ⟨y,(le_add_of_nonneg_right (Nat.cast_nonneg N) : R≤R+(N:ℝ)).trans_lt hy,rfl⟩
  by_cases t:x∈⋃i,T i N
  · obtain ⟨i,hi⟩ := mem_iUnion.mp t
    have ne := near i x (td i (Finset.le_sup (f:=n) (Finset.mem_univ i)) hi)
    have tri:=norm_sub_le (Y x-P i) (-P i)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tri
    have p:=bp (P i) ⟨i,rfl⟩
    exact False.elim (by linarith only [tri,p,ne,hx,le_max_right k (c+1)])
  · have kx:=bk (Y x) ⟨x,fun g=>g.elim t h,rfl⟩
    exact False.elim ((le_max_left k (c+1) |>.trans_lt hx).not_ge kx)

theorem actual_recovery_native_punctures_carry_the_real_lapse_and_construct_published_MP_model
    {B Ω:Type*} {k:ℕ} [TopologicalSpace B] [T2Space B] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (Y:B→SpaceModel) (Yl:IsLocalHomeomorph Y) (p:Fin k→SpaceModel) (inj:Injective p)
    (F:B≃ₜEndAvoid p) (read:∀q,(F q).val=Y q)
    (cyl:Fin k→ℝ×Ω→B) (height:Fin k→B→ℝ) (start:Fin k→ℝ)
    (cont:∀i,ContinuousOn (cyl i) (Ici (start i) ×ˢ (univ:Set Ω)))
    (ht:∀i s,s≥start i→∀z,height i (cyl i (s,z))=s)
    (top:∀i s,s≥start i→IsOpen (actualRecoveryTail (cyl i) s))
    (opp:∀i s,s≥start i→IsOpen (actualRecoveryTail (cyl i) s∪actualRecoveryTransverseCut (cyl i) s)ᶜ)
    (lim:∀i V,V∈𝓝 (p i)→∃S,∀s≥S,∀z,Y (cyl i (s,z))∈V)
    (outer:SpaceModel→B) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (R L:ℝ)
    (err:∀y,R<‖y‖→‖Y (outer y)-A y‖≤L)
    (core:∀n:ℕ,IsCompact ((⋃i,actualRecoveryTail (cyl i) (start i+(n:ℝ)))∪actualWrittenOuterTail outer R n)ᶜ)
    (N:B→ℝ) (np:∀q,0<N q) (V:SpaceModel→ℝ) (nv:∀q,V (Y q)=(N q)⁻¹)
    (v2:ContDiffOn ℝ 2 V (range p)ᶜ) (lap:∀y∉range p,actualMPWrittenLaplacian V y=0)
    (inner:∀i ε,0<ε→∃S,∀s≥S,∀z,N (cyl i (s,z))<ε)
    (grow:∀D:ℝ,∃S,∀y,S≤‖y‖→D<N (outer y)) :
    ∃P:MPCenters k,(∀i,P.mpActualEuclideanCenter i=p i) ∧ (∀q,V (Y q)=P.mpActualSameEuclideanHarmonicDeviation (Y q)) ∧
      (∀y∉range p,V y=P.mpActualSameEuclideanHarmonicDeviation y) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Fin k) (r : ℝ), 0 < r → r < δ → actualMPOuterRadialFlux V (p i) r = -4*Real.pi*P.mass i := by
  classical
  obtain ⟨E,rE⟩:=actual_recovery_univalent_development_recovers_restricted_sheet Y p F read
  have isolate:=actual_recovery_small_punctured_ball_at_any_physical_depth Y Yl p E rE cyl height start cont ht top opp lim
  have pole:=actual_recovery_inverse_lapse_tends_to_infinity_at_puncture Y p E rE cyl isolate N np V nv inner
  let T:=fun i (n:ℕ)=>actualRecoveryTail (cyl i) (start i+(n:ℝ))
  have td (i:Fin k) : Antitone (T i) := by
    intro n m h q
    rintro ⟨⟨t,z⟩,⟨hk,_⟩,rfl⟩
    refine ⟨(t,z),⟨?_,trivial⟩,rfl⟩
    have le:(n:ℝ)≤m:=Nat.cast_le.mpr h
    change start i+(n:ℝ)<t
    linarith only [le,show start i+(m:ℝ)<t from hk]
  have close (i:Fin k) : ∃n,∀q∈T i n,‖Y q-p i‖≤1 := by
    obtain ⟨S,hs⟩:=lim i (ball (p i) 1) (ball_mem_nhds _ zero_lt_one)
    obtain ⟨n,hn⟩:=exists_nat_gt (S-start i)
    refine ⟨n,?_⟩
    rintro _ ⟨⟨t,z⟩,⟨hp,_⟩,rfl⟩
    have b:=hs t (by linarith only [hn,show start i+(n:ℝ)<t from hp]) z
    exact (show ‖Y (cyl i (t,z))-p i‖<1 from b).le
  have far:=actual_recovery_all_far_fibers_of_genuine_punctures_stay_on_outer_section Y Yl.continuous p T td close outer R core
  have ge (y:SpaceModel) (hy:y∉range p) : ∃q,Y q=y := by
    let q:=F.symm ⟨y,hy⟩
    exact ⟨q,(read q).symm.trans (congrArg Subtype.val (F.apply_symm_apply ⟨y,hy⟩))⟩
  obtain ⟨c,hc⟩:=(finite_range p).isCompact.isBounded.exists_norm_le
  have er:=actual_recovery_inverse_lapse_uniform_far_decay Y outer N np V nv R L A far err grow
    ⟨c,fun y hy=>ge y (fun h=>hy.not_ge (hc y h))⟩
  obtain ⟨m,mp,eq,d,dp,flux⟩:=actual_MP_positive_harmonic_finite_pole_representation p inj V v2 lap
    (fun y hy=>by obtain ⟨q,rfl⟩:=ge y hy;rw [nv];exact inv_pos.mpr (np q)) pole er
  let P:MPCenters k := ⟨fun i=>WithLp.ofLp (p i),m,mp,fun i j h=>inj (congrArg (WithLp.toLp 2) h)⟩
  have no (q:B) : Y q∉range p := by rw [←read];exact (F q).property
  exact ⟨P,fun _=>rfl,fun q=>eq (Y q) (no q),eq,d,dp,flux⟩

#print axioms actual_recovery_univalent_development_recovers_restricted_sheet
#print axioms actual_recovery_all_far_fibers_of_genuine_punctures_stay_on_outer_section
#print axioms actual_recovery_native_punctures_carry_the_real_lapse_and_construct_published_MP_model
end
end EMClassification.Tod3.Recovery