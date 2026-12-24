import C30RSeatEndsOneTruncation
import Mathlib.Topology.Separation.Hausdorff
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- Any truncation strictly inside the true working band has compact
preimage above every compact orbit set not meeting its physical rim.
Only the zero-radius escape is used, not a global properness axiom for
a collar map or compactness of a punctured interval. -/
theorem a_deep_actual_reference_collar_has_compact_preimages_away_from_its_true_truncation_rim
    {C Q:Type*}[TopologicalSpace C][CompactSpace C][TopologicalSpace Q][T2Space Q]
    (b:ℝ×C→Q)(R r:ℝ)(rp:0<r)(strict:r<R)
    (reg:ContinuousOn b (Ioo 0 R ×ˢ (univ:Set C)))
    (escape:∀K:Set Q,IsCompact K→∃a>0,∀t,0<t→t<a→∀y,b (t,y)∉K)
    (K:Set Q)(compact:IsCompact K)(rim:∀y:C,b (r,y)∉K):
    IsCompact {z:ℝ×C|z.1∈Ioo 0 r ∧ b z∈K}:=by
  obtain ⟨a,ap,far⟩:=escape K compact
  let j:=min (r/2) (a/2)
  have jp:0<j:=lt_min (by linarith) (by linarith)
  have ja:j<a:=(min_le_right _ _).trans_lt (half_lt_self ap)
  let J:=Icc j r ×ˢ (univ:Set C)
  have cj:IsCompact J:=isCompact_Icc.prod isCompact_univ
  letI :CompactSpace J:=isCompact_iff_compactSpace.mp cj
  have fit:J⊆ (Ioo 0 R ×ˢ (univ:Set C)):=fun _ p=>⟨⟨jp.trans_le p.1.1,p.1.2.trans_lt strict⟩,p.2⟩
  have cb:Continuous (fun x:J=>b x.val):=continuousOn_iff_continuous_restrict.mp (reg.mono fit)
  have small:IsCompact ((fun x:J=>b x.val) ⁻¹' K):=(compact.isClosed.preimage cb).isCompact
  convert small.image continuous_subtype_val using 1
  ext z
  constructor
  · rintro ⟨⟨t0,tr⟩,hit⟩
    have lower:j≤z.1:=by by_contra! no;exact far z.1 t0 (no.trans ja) z.2 hit
    exact ⟨⟨z,⟨⟨lower,tr.le⟩,mem_univ _⟩⟩,hit,rfl⟩
  · rintro ⟨⟨z,hz⟩,hit,rfl⟩
    have lt:z.1<r:=lt_of_le_of_ne hz.1.2 (by
      intro eq
      have here:b z∈K:=hit
      have et:(r,z.2)=z:=Prod.ext eq.symm rfl
      exact (rim z.2) (by rw [et];exact here))
    exact ⟨⟨jp.trans_le hz.1.1,lt⟩,hit⟩

/-- All escaping compact-angle collars have disjoint deep images, provided
actual preimages of each orbit beyond the one compact core are unique.
This concludes injectivity for tagged physical points, simultaneously
across different collars and on each one. The parameter retains the
original angular label; it has not been replaced by a copy of the end set. -/
theorem the_actual_single_branch_count_outside_one_compact_core_makes_all_sufficiently_deep_reference_collars_jointly_injective
    {Q I:Type*}[TopologicalSpace Q](C:I→Type*)(b:∀i,ℝ×C i→Q)(r:I→ℝ)(rp:∀i,0<r i)
    (K:Set Q)(esc:∀i,∃a>0,∀t,0<t→t<a→∀y,b i (t,y)∉K)
    (count:∀q∉K,∃! w:(i:I)×(ℝ×C i),w.2.1∈Ioo 0 (r w.1) ∧ b w.1 w.2=q):
    ∃s:I→ℝ,(∀i,0<s i ∧ s i<r i) ∧
      (∀i,∀p:ℝ×C i,p.1∈Ioo 0 (s i)→b i p∉K) ∧
      InjOn (fun w:(i:I)×(ℝ×C i)=>b w.1 w.2) {w|w.2.1∈Ioo 0 (s w.1)} ∧
      Pairwise (fun i j=>Disjoint (b i '' {p:ℝ×C i|p.1∈Ioo 0 (s i)}) (b j '' {p:ℝ×C j|p.1∈Ioo 0 (s j)})):=by
  classical
  choose a ap avoid using esc
  let s:=fun i=>min (r i/2) (a i/2)
  have limits(i:I):0<s i ∧ s i<r i:=⟨lt_min (half_pos (rp i)) (half_pos (ap i)),(min_le_left _ _).trans_lt (half_lt_self (rp i))⟩
  have clean(i:I)(p:ℝ×C i)(hp:p.1∈Ioo 0 (s i)):b i p∉K:=avoid i p.1 hp.1 (hp.2.trans ((min_le_right _ _).trans_lt (half_lt_self (ap i)))) p.2
  have inj:InjOn (fun w:(i:I)×(ℝ×C i)=>b w.1 w.2) {w|w.2.1∈Ioo 0 (s w.1)}:=by
    intro x hx y hy eq
    obtain ⟨z,hz,uniq⟩:=count (b x.1 x.2) (clean _ _ hx)
    exact (uniq x ⟨⟨hx.1,hx.2.trans (limits _).2⟩,rfl⟩).trans
      (uniq y ⟨⟨hy.1,hy.2.trans (limits _).2⟩,eq.symm⟩).symm
  refine ⟨s,limits,clean,inj,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro q ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
  exact ne (congrArg Sigma.fst (inj (x₁:=⟨i,x⟩) (x₂:=⟨j,y⟩) hx hy (ex.trans ey.symm)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_deep_actual_reference_collar_has_compact_preimages_away_from_its_true_truncation_rim
#print axioms EMClassification.C30RSeatEnds.the_actual_single_branch_count_outside_one_compact_core_makes_all_sufficiently_deep_reference_collars_jointly_injective
