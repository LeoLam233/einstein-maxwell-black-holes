import TOD2_C30R_ACTUAL_THE_TRUE_STATIC_TAILS_AND_THEIR_MEASURED_SAME_DEVELOPMENT_LIMITS_GIVE_ALL_DISTINCT_PUNCTURES_WITHOUT_HIDDEN_CYLINDER_SPEED_ASSUMPTIONS_M462
import TOD2_ANY_END_KID_ACTUAL_FAR_REGION_PRECONNECTED_R3
import C30RSeatSpin.IntrinsicPhysicalEndBijection

/-! The static recognition receipt already contains the correct compact
remainder after deleting strict open tails. Its closed inward cuts supply
compact escape even without continuity of a separately extended depth on
the whole slice. It is therefore the original full intrinsic end book,
not an additional model cylinder or the complement of a closed tail. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinClifford SpinObstruction.C30RSeatSpin
open scoped Topology
noncomputable section
set_option autoImplicit false

private theorem decreasing_closed_sets_with_no_common_point_escape_every_compact
    {Q:Type*} [TopologicalSpace Q] (L:ℕ→Set Q) (closed:∀n,IsClosed (L n))
    (small:Antitone L) (empty:∀q:Q,∃n,q∉L n)
    (K:Set Q) (cK:IsCompact K) : ∃n,Disjoint (L n) K := by
  classical
  obtain ⟨s,cover⟩:=cK.elim_finite_subcover (fun n=>(L n)ᶜ)
    (fun n=>(closed n).isOpen_compl) (fun q _=>by
      obtain ⟨n,hn⟩:=empty q
      exact mem_iUnion.mpr ⟨n,hn⟩)
  refine ⟨s.sup id,Set.disjoint_left.mpr ?_⟩
  intro q lq kq
  have hh:=cover kq
  obtain ⟨n,hn,no⟩:=mem_iUnion₂.mp hh
  exact no (small (show n≤s.sup id from Finset.le_sup (f:=id) hn) lq)

theorem kn_actual_the_true_static_topology_already_owns_its_full_intrinsic_old_cofinal_basis
    {Q Ω:Type*} [TopologicalSpace Q] [TopologicalSpace Ω] [PreconnectedSpace Ω] [Nonempty Ω]
    (e:OpenPartialHomeomorph Q SpaceModel) (R:ℝ) (rp:0≤R) {k:ℕ}
    (E:KnActualStaticEndTopologicalReceipt e.symm R k Ω)
    (outTarget:{y:SpaceModel | R≤‖y‖}⊆e.target)
    (outClosed:∀n:ℕ,IsClosed {q:Q | q∈e.source ∧ R+(n:ℝ)≤‖e q‖})
    (different:∀i,Disjoint (actualWrittenOuterTail e.symm R 0)
      (actualRecoveryTail (E.cylinder i) (E.start i))) :
    ∃ A:CofinalPhysicalEndBasis Q (Option (Fin k)),
      (∀n,A.tail none n={q:Q | q∈e.source ∧ R+(n:ℝ)<‖e q‖}) ∧
      (∀i n,A.tail (some i) n=actualRecoveryTail (E.cylinder i) (E.start i+(n:ℝ))) := by
  classical
  let X:=fun n:ℕ=>{y:SpaceModel | R+(n:ℝ)<‖y‖}
  let O:=actualWrittenOuterTail e.symm R
  let I:=fun i:Fin k=>fun n:ℕ=>actualRecoveryTail (E.cylinder i) (E.start i+(n:ℝ))
  let V:Option (Fin k)→ℕ→Set Q:=fun j n=>j.elim (O n) (fun i=>I i n)
  have eT(n:ℕ):X n⊆e.target := by
    intro y hy
    apply outTarget
    change R≤‖y‖
    exact (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans (show R+(n:ℝ)<‖y‖ from hy).le
  have read(n:ℕ):O n={q:Q | q∈e.source ∧ R+(n:ℝ)<‖e q‖} := by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩
      have tt:=eT n hy
      exact ⟨e.map_target tt,by rw [e.right_inv tt];exact hy⟩
    · intro h
      exact ⟨e q,h.2,e.left_inv h.1⟩
  have beginAt(i:Fin k)(n:ℕ):E.start i≤E.start i+(n:ℝ):=le_add_of_nonneg_right (Nat.cast_nonneg n)
  have oOpen(n:ℕ):IsOpen (O n):=by rw [read];exact e.continuousOn.norm.isOpen_inter_preimage e.open_source isOpen_Ioi
  have oConn(n:ℕ):IsConnected (O n) := by
    have rn:0≤R+(n:ℝ):=add_nonneg rp (Nat.cast_nonneg n)
    let w:SpaceModel:=EuclideanSpace.single 0 (1:ℝ)
    have wn:‖w‖=1:=by simp [w]
    have nonempty:(X n).Nonempty:=by
      refine ⟨(R+(n:ℝ)+1) • w,?_⟩
      change R+(n:ℝ)<‖(R+(n:ℝ)+1) • w‖
      rw [norm_smul,wn,Real.norm_of_nonneg (by linarith only [rn]),mul_one]
      exact lt_add_one _
    have h:IsConnected (X n):=⟨nonempty,actual_marked_AF_tail_is_preconnected _ rn⟩
    exact h.image e.symm (e.symm.continuousOn.mono (eT n))
  have iConn(i:Fin k)(n:ℕ):IsConnected (I i n) := by
    let a:=E.start i+(n:ℝ)
    have sub:IsPreconnected (Ioi a ×ˢ (univ:Set Ω)):=isPreconnected_Ioi.prod isPreconnected_univ
    have ne:(Ioi a ×ˢ (univ:Set Ω)).Nonempty := by
      obtain ⟨z⟩:=‹Nonempty Ω›
      exact ⟨(a+1,z),mem_Ioi.mpr (lt_add_one a),mem_univ _⟩
    exact (show IsConnected (Ioi a ×ˢ (univ:Set Ω)) from ⟨ne,sub⟩).image (E.cylinder i)
      ((E.cont i).mono (fun _ x=>⟨(beginAt i n).trans (show a < _ from x.1).le,x.2⟩))
  have oEscape(K:Set Q)(hK:IsCompact K):∃n,Disjoint (O n) K := by
    let L:=fun n:ℕ=>{q:Q | q∈e.source ∧ R+(n:ℝ)≤‖e q‖}
    have anti:Antitone L := by
      intro n m nm q hq
      have h:(n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr nm
      exact ⟨hq.1,(show R+(n:ℝ)≤R+(m:ℝ) by linarith only [h]).trans hq.2⟩
    have no(q:Q):∃n,q∉L n:=by
      obtain ⟨n,hn⟩:=exists_nat_gt (‖e q‖-R)
      refine ⟨n,fun h=>?_⟩
      linarith only [hn,show R+(n:ℝ)≤‖e q‖ from h.2]
    obtain ⟨n,D⟩:=decreasing_closed_sets_with_no_common_point_escape_every_compact L outClosed anti no K hK
    exact ⟨n,D.mono (fun q h=>by have hh: q∈{x:Q | x∈e.source ∧ R+(n:ℝ)<‖e x‖}:= (read n) ▸ h;exact ⟨hh.1,hh.2.le⟩) (fun _ h=>h)⟩
  have iEscape(i:Fin k)(K:Set Q)(hK:IsCompact K):∃n,Disjoint (I i n) K := by
    let L:=fun n:ℕ=>E.cylinder i '' (Ici (E.start i+(n:ℝ)) ×ˢ (univ:Set Ω))
    have closed(n:ℕ):IsClosed (L n) := by
      let a:=E.start i+(n:ℝ)
      have same:L n=actualRecoveryTail (E.cylinder i) a ∪ actualRecoveryTransverseCut (E.cylinder i) a := by
        have sets:(Ici a ×ˢ (univ:Set Ω))=(Ioi a ×ˢ (univ:Set Ω)) ∪ ({a} ×ˢ (univ:Set Ω)) := by
          ext z
          simp only [mem_prod,mem_univ,mem_Ici,mem_Ioi,mem_union,mem_singleton_iff,and_true]
          exact ⟨fun h=>h.lt_or_eq.imp id Eq.symm,fun h=>h.elim le_of_lt (fun h=>h.ge)⟩
        change E.cylinder i '' (Ici a ×ˢ (univ:Set Ω)) =
          E.cylinder i '' (Ioi a ×ˢ (univ:Set Ω)) ∪ E.cylinder i '' ({a} ×ˢ (univ:Set Ω))
        rw [sets,image_union]
      rw [same]
      exact isOpen_compl_iff.mp (E.sideOpen i a (beginAt i n))
    have anti:Antitone L := by
      intro n m nm q
      rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
      have hh:(n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr nm
      exact ⟨(t,z),⟨(show E.start i+(n:ℝ)≤E.start i+(m:ℝ) by linarith only [hh]).trans ht,hz⟩,rfl⟩
    have empty(q:Q):∃n,q∉L n := by
      obtain ⟨n,hn⟩:=exists_nat_gt (E.height i q-E.start i)
      refine ⟨n,?_⟩
      rintro ⟨⟨t,z⟩,⟨ht,_⟩,eq⟩
      have ht':E.start i+(n:ℝ)≤t:=ht
      have hr:= E.ht i t ((beginAt i n).trans ht') z
      change E.cylinder i (t,z)=q at eq
      rw [eq] at hr
      linarith only [hn,ht',hr]
    obtain ⟨n,D⟩:=decreasing_closed_sets_with_no_common_point_escape_every_compact L closed anti empty K hK
    refine ⟨n,D.mono ?_ (fun _ h=>h)⟩
    rintro q ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    exact ⟨(t,z),⟨(show E.start i+(n:ℝ)<t from ht).le,hz⟩,rfl⟩
  have op(j:Option (Fin k))(n:ℕ):IsOpen (V j n) := by
    cases j with
    | none => exact oOpen n
    | some i => exact E.tailOpen i _ (beginAt i n)
  have conn(j:Option (Fin k))(n:ℕ):IsConnected (V j n) := by
    cases j with
    | none => exact oConn n
    | some i => exact iConn i n
  have narrow(j:Option (Fin k)):Antitone (V j) := by
    cases j with
    | none => exact actual_recovery_written_outer_antitone e.symm R
    | some i =>
      intro n m nm q
      rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
      have hh:(n:ℝ)≤(m:ℝ):=Nat.cast_le.mpr nm
      exact ⟨(t,z),⟨(show E.start i+(n:ℝ)≤E.start i+(m:ℝ) by linarith only [hh]).trans_lt ht,hz⟩,rfl⟩
  have sep(j l:Option (Fin k))(h:j≠l):Disjoint (V j 0) (V l 0):=by
    cases j with
    | none =>
      cases l with
      | none => exact (h rfl).elim
      | some i => simpa only [V,I,O,Option.elim_none,Option.elim_some,Nat.cast_zero,add_zero] using different i
    | some i =>
      cases l with
      | none => simpa only [V,I,O,Option.elim_none,Option.elim_some,Nat.cast_zero,add_zero] using (different i).symm
      | some j => exact E.separate i j (fun eq=>h (congrArg some eq)) _ _ (beginAt i _) (beginAt j _)
  have comp(n:ℕ):IsCompact (⋃j,V j n)ᶜ:=by
    have same:(⋃j,V j n) = (⋃ i,I i n) ∪ O n := by
      ext q
      constructor
      · intro h
        obtain ⟨j,h⟩:=mem_iUnion.mp h
        cases j with
        | none => exact Or.inr h
        | some i => exact Or.inl (mem_iUnion.mpr ⟨i,h⟩)
      · rintro (h|h)
        · obtain ⟨i,h⟩:=mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨some i,h⟩
        · exact mem_iUnion.mpr ⟨none,h⟩
    rw [same]
    exact E.compactCore R le_rfl n
  have esc(j:Option (Fin k))(K:Set Q)(hK:IsCompact K):∃n,Disjoint (V j n) K := by
    cases j with
    | none => exact oEscape K hK
    | some i => exact iEscape i K hK
  exact ⟨⟨V,op,conn,narrow,sep,comp,esc⟩,read,fun _ _=>rfl⟩

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_static_topology_already_owns_its_full_intrinsic_old_cofinal_basis
