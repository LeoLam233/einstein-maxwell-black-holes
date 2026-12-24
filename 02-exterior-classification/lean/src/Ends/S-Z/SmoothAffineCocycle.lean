import C30RSeatEndsJointAffine
import C30RSeatEndsUnifiedOrdinary
import Mathlib.Geometry.Manifold.Algebra.LieGroup
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section

private theorem smoothPairAt {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
    {n:ℕ∞ω}{p q:X→ℝ×ℝ}{x:X}
    (hp:ContMDiffAt 𝓘(ℝ,A) (RModel.prod RModel) n p x)(hq:ContMDiffAt 𝓘(ℝ,A) (RModel.prod RModel) n q x)
    (nz:(p x).2≠0):
    ContMDiffAt 𝓘(ℝ,A) (RModel.prod RModel) n (fun y=>affinePairComposition (p y) (q y)) x:=
  ((hq.fst.div₀ hp.snd nz).add hp.fst).prodMk (hp.snd.mul hq.snd)

/-- All order transverse and time regularity of a true affine receipt is
transported by the actual positive affine cocycle, not by differentiation
of an arbitrarily selected null mark. The compact strip can shrink with
the derivative order. -/
theorem physical_affine_cocycle_is_jointly_smooth_for_every_real_time_when_every_finite_order_is_verified_on_its_own_zero_time_angle_neighborhoods
    {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
    [IsManifold 𝓘(ℝ,A) ∞ X][CompactSpace X](P:ℝ→X→X)
    (pc:∀t,ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (P t))
    (B:ℝ→X→ℝ×ℝ)(nz:∀s x,(B s x).2≠0)
    (law:∀s t x,B (s+t) x=affinePairComposition (B s (P t x)) (B t x))
    (localB:∀n:ℕ,∀x,∀ᶠ a:ℝ×X in 𝓝 ((0:ℝ),x),ContMDiffAt (RModel.prod 𝓘(ℝ,A)) (RModel.prod RModel) n (fun z:ℝ×X=>B z.1 z.2) a):
    ContMDiff (RModel.prod 𝓘(ℝ,A)) (RModel.prod RModel) ∞ (fun z:ℝ×X=>B z.1 z.2):=by
  apply contMDiff_infty.mpr
  intro n
  let I:=𝓘(ℝ,A)
  let J:=RModel.prod I
  let L:=RModel.prod RModel
  let f:=fun z:ℝ×X=>B z.1 z.2
  let S:Set (ℝ×X):={a|ContMDiffAt J L n f a}
  have axis:({0}:Set ℝ)×ˢ(univ:Set X)⊆interior S:=by
    rintro ⟨s,x⟩ ⟨hz,_⟩
    have z:s=0:=hz;subst s
    exact mem_interior_iff_mem_nhds.mpr (localB n x)
  obtain ⟨O,V,oo,_,oz,full,strip⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=X)) isOpen_interior axis
  have at0:(0:ℝ)∈O:=oz (mem_singleton 0)
  have small(t:ℝ)(ht:t∈O):ContMDiff I L n (B t):=by
    intro x
    have atx:ContMDiffAt J L n f (t,x):=interior_subset (strip ⟨ht,full (mem_univ x)⟩)
    exact atx.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have allP(t:ℝ):ContMDiff I I n (P t):=(pc t).of_le (by simp)
  have add(s t:ℝ)(one:ContMDiff I L n (B s))(two:ContMDiff I L n (B t)):ContMDiff I L n (B (s+t)):=by
    rw [funext (law s t)]
    exact fun x=>smoothPairAt ((one.comp (allP t)).contMDiffAt) two.contMDiffAt (nz _ _)
  let times:Set ℝ:={t|ContMDiff I L n (B t)}
  have step(s:ℝ):∀ᶠ t:ℝ in 𝓝 s,t∈times↔s∈times:=by
    have c:Tendsto (fun t:ℝ=>t-s) (𝓝 s) (𝓝 0):=by simpa only [sub_self] using (show Continuous (fun t:ℝ=>t-s) by fun_prop).tendsto s
    have d:Tendsto (fun t:ℝ=>s-t) (𝓝 s) (𝓝 0):=by simpa only [sub_self] using (show Continuous (fun t:ℝ=>s-t) by fun_prop).tendsto s
    filter_upwards [c.eventually (oo.mem_nhds at0),d.eventually (oo.mem_nhds at0)] with t ts st
    exact ⟨fun v=>sub_add_cancel s t ▸ add (s-t) t (small _ st) v,fun v=>sub_add_cancel t s ▸ add (t-s) s (small _ ts) v⟩
  have op:IsOpen times:=isOpen_iff_mem_nhds.mpr fun s h=>(step s).mono (fun _ d=>d.mpr h)
  have no:IsOpen timesᶜ:=isOpen_iff_mem_nhds.mpr fun s h=>(step s).mono (fun _ d v=>h (d.mp v))
  have every:times=univ:=(show IsClopen times from ⟨isOpen_compl_iff.mp no,op⟩).eq_univ ⟨0,small 0 at0⟩
  have fixed(s:ℝ):ContMDiff I L n (B s):=by change s∈times;rw [every];exact mem_univ s
  rintro w
  let sh:=fun z:ℝ×X=>(z.1-w.1,P w.1 z.2)
  have sc:ContMDiff J J n sh:=(contMDiff_fst.sub contMDiff_const).prodMk ((allP w.1).comp contMDiff_snd)
  have atOrigin:sh w=(0,P w.1 w.2):=Prod.ext (sub_self w.1) rfl
  have near:ContMDiffAt J L n f (sh w):=atOrigin ▸ (localB n (P w.1 w.2)).self_of_nhds
  have a:ContMDiffAt J L n (f∘sh) w:=near.comp w sc.contMDiffAt
  have b:ContMDiffAt J L n (fun z:ℝ×X=>B w.1 z.2) w:=((fixed w.1).comp contMDiff_snd).contMDiffAt
  have duo:=((b.fst.div₀ a.snd (nz _ _)).add a.fst).prodMk (a.snd.mul b.snd)
  have join:ContMDiffAt J L n (fun z=>affinePairComposition (f (sh z)) (B w.1 z.2)) w:=duo
  apply join.congr_of_eventuallyEq
  filter_upwards [] with z
  exact ((law (z.1-w.1) w.1 z.2).symm.trans (congrArg (fun t:ℝ=>B t z.2) (sub_add_cancel z.1 w.1))).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.physical_affine_cocycle_is_jointly_smooth_for_every_real_time_when_every_finite_order_is_verified_on_its_own_zero_time_angle_neighborhoods
