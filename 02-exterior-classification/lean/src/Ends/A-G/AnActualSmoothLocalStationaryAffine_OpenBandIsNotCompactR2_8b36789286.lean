import C30RSeatEndsSmoothAffineCocycle
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
 [IsManifold 𝓘(ℝ,A) ∞ X]

/-- Continue along each actual orbit rather than along the boundary of its
open angular band. Both components, displacement AND positive speed, of
the very same affine reading and the angular recipient are C∞ jointly in
stationary time and the angular mark. Zero-time C∞ means for each finite
order on its own neighborhood, not a fictitious common C∞ shrink. -/
theorem the_same_local_physical_stationary_affine_cocycle_has_all_its_space_and_time_derivatives_on_an_arbitrary_open_invariant_angular_band_without_compactness
    (P:ℝ→X→X)(C:ℝ→X→ℝ×ℝ)(pc:Continuous (fun z:ℝ×X=>P z.1 z.2))
    (grp:∀s t x,P (s+t) x=P s (P t x))(cp:∀s x,(C s x).2≠0)
    (law:∀s t x,C (s+t) x=affinePairComposition (C s (P t x)) (C t x)):
    let I:=𝓘(ℝ,A);let J:=RModel.prod I;let L:=RModel.prod RModel
    let G:=fun z:ℝ×X=>P z.1 z.2;let B:=fun z:ℝ×X=>C z.1 z.2
    (∀(n:ℕ)(x:X),∀ᶠ z:ℝ×X in 𝓝 ((0:ℝ),x),
      ContMDiffAt J I n G z ∧ ContMDiffAt J L n B z)→
       ContMDiff J I ∞ G ∧ ContMDiff J L ∞ B:=by
  intro I J L G B germs
  have finiteOrder(n:ℕ):ContMDiff J I n G ∧ ContMDiff J L n B:=by
    have seed:=germs n
    let Good:=fun (t:ℝ)(x:X)=>ContMDiffAt I I n (P t) x ∧ ContMDiffAt I L n (C t) x
    have init(x:X):∀ᶠ z:ℝ×X in 𝓝 ((0:ℝ),x),Good z.1 z.2:=by
      filter_upwards [seed x] with z h
      have pair : ContMDiffAt I J n (fun y:X=>(z.1,y)) z.2 := contMDiffAt_const.prodMk contMDiffAt_id
      have hp : ContMDiffAt J I n G (z.1,z.2) := h.1
      have hc : ContMDiffAt J L n B (z.1,z.2) := h.2
      have pp := hp.comp (f:=fun y:X=>(z.1,y)) z.2 pair
      have cc := hc.comp (f:=fun y:X=>(z.1,y)) z.2 pair
      exact ⟨pp,cc⟩
    have add(s t:ℝ)(x:X)(h:Good s (P t x))(k:Good t x):Good (s+t) x:=by
      have d:ContMDiffAt I L n (C s∘P t) x:=h.2.comp x k.1
      have j:ContMDiffAt I L n (fun y=>affinePairComposition (C s (P t y)) (C t y)) x:=
        ((k.2.fst.div₀ d.snd (cp s (P t x))).add d.fst).prodMk (d.snd.mul k.2.snd)
      exact ⟨(funext (grp s t)).symm ▸ h.1.comp x k.1,(funext (law s t)).symm ▸ j⟩
    have all(t:ℝ)(x:X):Good t x:=by
      let times:Set ℝ:={s|Good s x}
      have near(s:ℝ):∀ᶠ u:ℝ in 𝓝 s,u∈times↔s∈times:=by
        have fw:Continuous (fun u:ℝ=>(u-s,P s x)):=(continuous_id.sub continuous_const).prodMk continuous_const
        have bw:Continuous (fun u:ℝ=>(s-u,P u x)):=(continuous_const.sub continuous_id).prodMk (pc.comp (continuous_id.prodMk continuous_const))
        have p:Tendsto (fun u:ℝ=>(u-s,P s x)) (𝓝 s) (𝓝 ((0:ℝ),P s x)):=by simpa only [sub_self] using fw.tendsto s
        have q:Tendsto (fun u:ℝ=>(s-u,P u x)) (𝓝 s) (𝓝 ((0:ℝ),P s x)):=by simpa only [sub_self] using bw.tendsto s
        filter_upwards [p.eventually (init (P s x)),q.eventually (init (P s x))] with u plus minus
        exact ⟨fun v=>sub_add_cancel s u ▸ add (s-u) u x minus v,fun v=>sub_add_cancel u s ▸ add (u-s) s x plus v⟩
      have op:IsOpen times:=isOpen_iff_mem_nhds.mpr (fun s hs=>(near s).mono (fun _ h=>h.mpr hs))
      have no:IsOpen timesᶜ:=isOpen_iff_mem_nhds.mpr (fun s hs=>(near s).mono (fun _ h v=>hs (h.mp v)))
      have entire:times=univ:=(show IsClopen times from ⟨isOpen_compl_iff.mp no,op⟩).eq_univ ⟨0,(init x).self_of_nhds⟩
      change t∈times;rw [entire];exact mem_univ t
    have joint(z:ℝ×X):ContMDiffAt J I n G z ∧ ContMDiffAt J L n B z:=by
      let s:=z.1;let x:=z.2
      let sh:=fun w:ℝ×X=>(w.1-s,P s w.2)
      have sc:ContMDiffAt J J n sh z:=(contMDiffAt_fst.sub contMDiffAt_const).prodMk ((all s x).1.comp z contMDiffAt_snd)
      have sh₀:sh z=(0,P s x):=Prod.ext (sub_self _) rfl
      have init':ContMDiffAt J I n G (sh z) ∧ ContMDiffAt J L n B (sh z):=sh₀.symm ▸ (seed (P s x)).self_of_nhds
      have ang:ContMDiffAt J I n (G∘sh) z:=init'.1.comp z sc
      have h:ContMDiffAt J L n (B∘sh) z:=init'.2.comp z sc
      have k:ContMDiffAt J L n (fun w:ℝ×X=>C s w.2) z:=(all s x).2.comp z contMDiffAt_snd
      have j:ContMDiffAt J L n (fun w:ℝ×X=>affinePairComposition (B (sh w)) (C s w.2)) z:=
        ((k.fst.div₀ h.snd (cp _ _)).add h.fst).prodMk (h.snd.mul k.snd)
      refine ⟨ang.congr_of_eventuallyEq ?_,j.congr_of_eventuallyEq ?_⟩
      · filter_upwards [] with w
        exact (congrArg (fun t=>P t w.2) (sub_add_cancel w.1 s)).symm.trans (grp _ _ _)
      · filter_upwards [] with w
        exact (congrArg (fun t=>C t w.2) (sub_add_cancel w.1 s)).symm.trans (law _ _ _)
    exact ⟨fun z=>(joint z).1,fun z=>(joint z).2⟩
  exact ⟨contMDiff_infty.mpr (fun n=>(finiteOrder n).1),contMDiff_infty.mpr (fun n=>(finiteOrder n).2)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_local_physical_stationary_affine_cocycle_has_all_its_space_and_time_derivatives_on_an_arbitrary_open_invariant_angular_band_without_compactness
