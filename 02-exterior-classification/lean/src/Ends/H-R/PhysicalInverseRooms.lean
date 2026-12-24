import C30RSeatEndsActualFibreNumber
import Mathlib.Topology.Separation.Hausdorff
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- A compact shelf over an actual target neighbourhood and the original
local coordinate inverses produce ONE common, evenly covered neighbourhood.
All branches here are indexed by the literal fibre. No covering map or
pre-supplied family of branches is assumed, including for an empty fibre. -/
theorem actual_local_reference_inverses_on_one_true_compact_shelf_cover_one_common_deep_neighborhood_and_no_other_branch_enters
    {X Q:Type*}[TopologicalSpace X][T2Space X][TopologicalSpace Q][T2Space Q]
    (D:Set X)(b:X→Q)(bc:ContinuousOn b D)(q:Q)(V K:Set Q)(vo:IsOpen V)(vq:q∈V)(vk:V⊆K)
    (compact:IsCompact {x:X|x∈D ∧ b x∈K})
    (charts:∀x∈D,∃e:OpenPartialHomeomorph X Q,x∈e.source ∧ e.source⊆D ∧ EqOn b e e.source):
    let T:={x:X|x∈D ∧ b x=q}
    T.Finite ∧ ∃W:Set Q,IsOpen W ∧ q∈W ∧ W⊆V ∧
      ∃(E:T→OpenPartialHomeomorph X Q)(U:T→Set X),
        Pairwise (fun p t=>Disjoint (U p) (U t)) ∧
        (∀p:T,IsOpen (U p) ∧ p.val∈U p ∧ U p⊆(E p).source ∧ U p⊆D ∧
          EqOn b (E p) (U p) ∧ W⊆(E p).target ∧ MapsTo (E p).symm W (U p) ∧ BijOn b (U p) W) ∧
        {x:X|x∈D ∧ b x∈W}=⋃p:T,U p:=by
  classical
  intro T
  let J:Set X:={x|x∈D ∧ b x∈K}
  letI :CompactSpace J:=isCompact_iff_compactSpace.mp compact
  have bcJ:Continuous (fun y:J=>b y.val):=continuousOn_iff_continuous_restrict.mp (bc.mono fun _ h=>h.1)
  have fibre:IsCompact T:=by
    have inJ:IsCompact ((fun y:J=>b y.val) ⁻¹' ({q}:Set Q)):=(isClosed_singleton.preimage bcJ).isCompact
    convert inJ.image continuous_subtype_val using 1
    ext x
    constructor
    · rintro ⟨xd,hq⟩
      have bk:b x∈K:=hq ▸ vk vq
      exact ⟨⟨x,xd,bk⟩,hq,rfl⟩
    · rintro ⟨y,h,rfl⟩;exact ⟨y.property.1,h⟩
  have localInj:∀x∈D,∃U:Set X,IsOpen U ∧ x∈U ∧ InjOn b (U∩D):=by
    intro x xd
    obtain ⟨E,xe,_,read⟩:=charts x xd
    exact ⟨E.source,E.open_source,xe,fun a ha c hc eq=>E.injOn ha.1 hc.1 ((read ha.1).symm.trans (eq.trans (read hc.1)))⟩
  have fin:T.Finite:=compact_genuine_local_inverse_fibre_is_finite D b q fibre localInj
  letI :Finite T:=fin.to_subtype
  obtain ⟨N,near,disjoint⟩:=fin.t2_separation
  choose E mem keep eq using fun p:T=>charts p.val p.property.1
  let O:=fun p:T=>(E p).source∩N p.val
  have oo(p:T):IsOpen (O p):=(E p).open_source.inter (near _).2
  have own(p:T):p.val∈O p:=⟨mem p,(near _).1⟩
  let A:=fun p:T=>(E p).target∩(E p).symm ⁻¹' O p
  have ao(p:T):IsOpen (A p):=(E p).symm.continuousOn.isOpen_inter_preimage (E p).open_target (oo p)
  have aq(p:T):q∈A p:=by
    have ep:E p p.val=q:=((eq p) (mem p)).symm.trans p.property.2
    rw [←ep];exact ⟨(E p).map_source (mem p),show (E p).symm ((E p) p.val)∈O p by rw [(E p).left_inv (mem p)];exact own p⟩
  let bad:=J\⋃p:T,O p
  have compactBad:IsCompact bad:=compact.diff (isOpen_iUnion oo)
  have ci:IsCompact (b '' bad):=compactBad.image_of_continuousOn (bc.mono fun _ h=>h.1.1)
  have absent:q∉b '' bad:=by
    rintro ⟨x,h,eq⟩
    let point:T:=⟨x,h.1.1,eq⟩
    exact h.2 (mem_iUnion.mpr ⟨point,own point⟩)
  let W:=(V∩⋂p:T,A p)∩(b '' bad)ᶜ
  have wo:IsOpen W:=(vo.inter (isOpen_iInter_of_finite ao)).inter ci.isClosed.isOpen_compl
  have qw:q∈W:=⟨⟨vq,mem_iInter.mpr aq⟩,absent⟩
  have wv:W⊆V:=fun _ h=>h.1.1
  have win(p:T):W⊆A p:=fun x hx=>mem_iInter.mp hx.1.2 p
  let U:=fun p:T=>O p∩b ⁻¹' W
  have uu(p:T):IsOpen (U p):=(bc.mono (fun _ h=>keep p h.1)).isOpen_inter_preimage (oo p) wo
  have disj:Pairwise (fun p t=>Disjoint (U p) (U t)):=by
    intro p t ne;apply Set.disjoint_left.mpr;intro x px tx
    exact Set.disjoint_left.mp (disjoint p.property t.property (fun h=>ne (Subtype.ext h))) px.1.2 tx.1.2
  refine ⟨fin,W,wo,qw,wv,E,U,disj,?_,?_⟩
  · intro p
    have wx:W⊆(E p).target:=fun _ h=>(win p h).1
    have back:MapsTo (E p).symm W (U p):=by
      intro z wz
      have inO: (E p).symm z∈O p:=(win p wz).2
      have val:b ((E p).symm z)=z:=((eq p) inO.1).trans ((E p).right_inv (wx wz))
      exact ⟨inO,show b ((E p).symm z)∈W by rw [val];exact wz⟩
    have native:EqOn b (E p) (U p):=fun _ h=>(eq p) h.1.1
    refine ⟨uu p,⟨own p,show b p.val∈W by rw [p.property.2];exact qw⟩,fun _ h=>h.1.1,fun _ h=>keep p h.1.1,native,wx,back,?_,?_,?_⟩
    · exact fun _ h=>h.2
    · exact fun x hx y hy h=>(E p).injOn hx.1.1 hy.1.1 ((native hx).symm.trans (h.trans (native hy)))
    · intro y hy;exact ⟨(E p).symm y,back hy,(native (back hy)).trans ((E p).right_inv (wx hy))⟩
  · ext x;constructor
    · rintro ⟨xd,xw⟩
      have all:x∈⋃p:T,O p:=by by_contra miss;exact xw.2 ⟨x,⟨⟨xd,vk (wv xw)⟩,miss⟩,rfl⟩
      obtain ⟨p,px⟩:=mem_iUnion.mp all
      exact mem_iUnion.mpr ⟨p,px,xw⟩
    · intro xw;obtain ⟨p,px⟩:=mem_iUnion.mp xw;exact ⟨keep p px.1.1,px.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_local_reference_inverses_on_one_true_compact_shelf_cover_one_common_deep_neighborhood_and_no_other_branch_enters
