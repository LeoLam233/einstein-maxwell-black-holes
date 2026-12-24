import C30RSeatEndsAffineLift
import Mathlib.Topology.Compactness.Compact
open Set Filter Function Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
def affinePairComposition (p q:ℝ×ℝ):ℝ×ℝ:=(readLift p q.1,p.2*q.2)

private theorem compositionContinuousAt {X:Type*}[TopologicalSpace X]{x:X}{p q:X→ℝ×ℝ}
    (pc:ContinuousAt p x)(qc:ContinuousAt q x)(nz:(p x).2≠0):
    ContinuousAt (fun y=>affinePairComposition (p y) (q y)) x:=
  ((qc.fst.div pc.snd nz).add pc.fst).prodMk (pc.snd.mul qc.snd)

/-- The all-time measured affine cocycle is jointly continuous as soon as its
actual local chart receipts are continuous on a neighborhood of zero at
each angle. Compactness is needed only on the angular base, not on the
affine line or its full attained interval. -/
theorem original_affine_cocycle_on_a_compact_angular_set_is_continuous_for_every_real_time_from_real_local_continuous_affine_receipts
    {X:Type*}[TopologicalSpace X][CompactSpace X](P:ℝ→X→X)
    (pc:Continuous (fun a:ℝ×X=>P a.1 a.2))(B:ℝ→X→ℝ×ℝ)(nz:∀s x,(B s x).2≠0)
    (law:∀s t x,B (s+t) x=affinePairComposition (B s (P t x)) (B t x))
    (localB:∀x,∀ᶠ a:ℝ×X in 𝓝 ((0:ℝ),x),ContinuousAt (fun z:ℝ×X=>B z.1 z.2) a):
    Continuous (fun z:ℝ×X=>B z.1 z.2):=by
  let f:=fun z:ℝ×X=>B z.1 z.2
  let G:Set (ℝ×X):={a|ContinuousAt f a}
  have basis:({0}:Set ℝ)×ˢ (univ:Set X)⊆interior G:=by
    rintro ⟨t,x⟩ ⟨hz,_⟩
    have h:t=0:=hz
    subst t;exact mem_interior_iff_mem_nhds.mpr (localB x)
  obtain ⟨I,V,io,_,centers,full,strip⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=X)) isOpen_interior basis
  have at0:(0:ℝ)∈I:=centers (mem_singleton 0)
  have small(t:ℝ)(ht:t∈I):Continuous (B t):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    have atx:ContinuousAt f (t,x):=interior_subset (strip ⟨ht,full (mem_univ x)⟩)
    exact atx.comp (f:=fun z:X=>(t,z)) (g:=f) (continuous_const.prodMk continuous_id).continuousAt
  have allP(t:ℝ):Continuous (P t):=pc.comp (continuous_const.prodMk continuous_id)
  have add(s t:ℝ)(one:Continuous (B s))(two:Continuous (B t)):Continuous (B (s+t)):=by
    rw [funext (law s t)]
    exact continuous_iff_continuousAt.mpr (fun x=>compositionContinuousAt (one.comp (allP t)).continuousAt two.continuousAt (nz _ _))
  let times:Set ℝ:={t|Continuous (B t)}
  have step(s:ℝ):∀ᶠ w:ℝ in 𝓝 s,w∈times↔s∈times:=by
    have c:Tendsto (fun w:ℝ=>w-s) (𝓝 s) (𝓝 0):=by
      have h:Continuous (fun w:ℝ=>w-s):=continuous_id.sub continuous_const
      simpa only [sub_self] using h.tendsto s
    have d:Tendsto (fun w:ℝ=>s-w) (𝓝 s) (𝓝 0):=by
      have h:Continuous (fun w:ℝ=>s-w):=continuous_const.sub continuous_id
      simpa only [sub_self] using h.tendsto s
    filter_upwards [c.eventually (io.mem_nhds at0),d.eventually (io.mem_nhds at0)] with w ws sw
    exact ⟨fun cw=>sub_add_cancel s w ▸ add (s-w) w (small _ sw) cw,fun cs=>sub_add_cancel w s ▸ add (w-s) s (small _ ws) cs⟩
  have op:IsOpen times:=isOpen_iff_mem_nhds.mpr (fun s hs=>(step s).mono fun _ h=>h.mpr hs)
  have no:IsOpen timesᶜ:=isOpen_iff_mem_nhds.mpr (fun s hs=>(step s).mono fun _ h w=>hs (h.mp w))
  have entire:times=univ:=(show IsClopen times from ⟨isOpen_compl_iff.mp no,op⟩).eq_univ ⟨0,small 0 at0⟩
  have fixed(s:ℝ):Continuous (B s):=by change s∈times;rw [entire];exact mem_univ s
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,x⟩
  let sh:=fun z:ℝ×X=>(z.1-s,P s z.2)
  have sc:Continuous sh:=(continuous_fst.sub continuous_const).prodMk ((allP s).comp continuous_snd)
  have near:ContinuousAt f (sh (s,x)):=by simpa only [sh,sub_self] using (localB (P s x)).self_of_nhds
  have ct:ContinuousAt (fun z:ℝ×X=>affinePairComposition (f (sh z)) (B s z.2)) (s,x):=
    compositionContinuousAt (near.comp sc.continuousAt) ((fixed s).comp continuous_snd).continuousAt (nz _ _)
  apply ct.congr_of_eventuallyEq
  filter_upwards [] with w
  exact ((law (w.1-s) s w.2).symm.trans (congrArg (fun t:ℝ=>B t w.2) (sub_add_cancel w.1 s))).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_affine_cocycle_on_a_compact_angular_set_is_continuous_for_every_real_time_from_real_local_continuous_affine_receipts
