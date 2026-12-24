import C30RTod5TheOriginalHeterogeneousMaterialAngularFieldsGiveTheSameIntrinsicPhysicalCapModelInEveryExactTerminalRoomR2
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace C30RSeatEnds
open Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uI uY uV uK
variable {I:Type uI}[Fintype I]{Y:I→Type uY}{V:I→Type uV}
  [∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)][∀i,NormedSpace ℝ (V i)]
  [∀i,ChartedSpace (V i) (Y i)]{K:I→Type uK}
local notation "Ω"=>(ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Book" => C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=V) Y

/-- The literal angular fields of the physical caps in the original
heterogeneous angular roster. The AF scale is already part of the
harmonic cap formula; only the inner screen and density acquire the
canonical factor from its own three Ernst traces. -/
def c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook
    (G:Book)(inner:I→Bool)(trace:∀i,Y i→ℝ×ℝ×ℝ):Book where
  Γ i s y:=if inner i then
      actualAngularCapCanonicalFactor s (G.γ i 1 y (G.Yfield i 1 y) (G.Yfield i 1 y))
        (trace i y).1 (trace i y).2.1 (trace i y).2.2 * G.Γ i 1 y
    else G.Γ i 1 y
  γ i s y:=if inner i then
      actualAngularCapCanonicalFactor s (G.γ i 1 y (G.Yfield i 1 y) (G.Yfield i 1 y))
        (trace i y).1 (trace i y).2.1 (trace i y).2.2 •
        c30rTod5NativeSharpEndScreen (E:=V i) (G.γ i 1 y) (G.Yfield i 1 y) (actualAngularCapJitter s)
    else G.γ i 1 y
  Yfield i _ y:=G.Yfield i 1 y
  Wfield i _ y:=G.Wfield i 1 y

private theorem tod5_same_actual_cap_rank_and_scale_rechart
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (g:E→L[ℝ]E→L[ℝ]ℝ)(B:F→L[ℝ]E)(J:E→L[ℝ]F)(v:E)(inv:B (J v)=v)
    (l h:ℝ):
    (h • c30rTod5NativeSharpEndScreen g v l).bilinearComp B B =
      h • c30rTod5NativeSharpEndScreen (g.bilinearComp B B) (J v) l:=by
  ext a b
  simp [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.bilinearComp,inv]

set_option maxHeartbeats 0 in
/-- Each real receiving angle reads the same intrinsic three traces
through its own inverse, so the deformed screen and density have one
honest smooth written family through both endpoints. The two drifts
come from the original chosen caps, not another stationary action. -/
theorem c30rTod5_the_same_true_heterogeneous_angles_and_their_native_ernst_potential_traces_pay_the_actual_closed_parameter_cap_fields
    (G:Book)(inner:I→Bool)(trace:∀i,Y i→ℝ×ℝ×ℝ)
    (θ:∀i,K i→OpenPartialHomeomorph (Y i) Ω)
    (θS:∀i k,ContMDiffOn (𝓘(ℝ,V i)) PC ∞ (θ i k) (θ i k).source)
    (θI:∀i k,ContMDiffOn PC (𝓘(ℝ,V i)) ∞ (θ i k).symm (θ i k).target)
    (p:∀i y,0<G.Γ i 1 y ∧ (∀u v,G.γ i 1 y u v=G.γ i 1 y v u) ∧ ∀v,v≠0→0<G.γ i 1 y v v)
    (htr:∀(j:Σ i,K i),ContDiffOn ℝ ∞ (fun z:Ω=>trace j.1 ((θ j.1 j.2).symm z)) (θ j.1 j.2).target)
    (old:∀j:Σ i,K i,
      let U:=({(1:ℝ)}:Set ℝ)×ˢ(θ j.1 j.2).target
      ContDiffOn ℝ ∞ (G.capGamma θ j) U ∧ ContDiffOn ℝ ∞ (G.capScreen θ j) U ∧
      ContDiffOn ℝ ∞ (G.capY θ j) U ∧ ContDiffOn ℝ ∞ (G.capW θ j) U):
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G inner trace
    (∀i,∀s∈Icc (0:ℝ) 1,∀y,0<G'.Γ i s y ∧ (∀u v,G'.γ i s y u v=G'.γ i s y v u) ∧
      ∀v,v≠0→0<G'.γ i s y v v) ∧
    ∀j:Σ i,K i,
      let U:=Icc (0:ℝ) 1×ˢ(θ j.1 j.2).target
      ContDiffOn ℝ ∞ (G'.capGamma θ j) U ∧ ContDiffOn ℝ ∞ (G'.capScreen θ j) U ∧
      ContDiffOn ℝ ∞ (G'.capY θ j) U ∧ ContDiffOn ℝ ∞ (G'.capW θ j) U:=by
  intro G'
  have pos(i:I)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(y:Y i):
      0<G'.Γ i s y ∧ (∀u v,G'.γ i s y u v=G'.γ i s y v u) ∧ ∀v,v≠0→0<G'.γ i s y v v:=by
    cases e:inner i
    · simpa only [G',c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,e,Bool.false_eq_true,↓reduceIte] using p i y
    · let tr:=trace i y
      let g₀ : V i→L[ℝ]V i→L[ℝ]ℝ := G.γ i 1 y
      let v₀ : V i := G.Yfield i 1 y
      let f₀ := actualAngularCapCanonicalFactor s (g₀ v₀ v₀) tr.1 tr.2.1 tr.2.2
      let H₀ : V i→L[ℝ]V i→L[ℝ]ℝ :=
        f₀ • c30rTod5NativeSharpEndScreen (E:=V i) g₀ v₀ (actualAngularCapJitter s)
      have h:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one (E:=V i)
        (univ:Set ℝ) (fun _=>s) (fun _=>G.Γ i 1 y) (fun _=>tr.1) (fun _=>tr.2.1) (fun _=>tr.2.2)
        (fun _=>g₀) (fun _=>v₀)
        contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
        (fun _ _=>hs) (fun _ _=>p i y)
      have h₀ : 0<f₀ * G.Γ i 1 y ∧ (∀u v,H₀ u v=H₀ v u) ∧ ∀u,u≠0→0<H₀ u u :=
        (h.2.2.1 (0:ℝ) (mem_univ _)).2
      have hΓ : G'.Γ i s y = f₀ * G.Γ i 1 y := by
        change (if inner i then _ else _) = _
        rw [if_pos (by rw [e])]
        rfl
      have hg : (G'.γ i s y : V i→L[ℝ]V i→L[ℝ]ℝ) = H₀ := by
        change (if inner i then _ else _) = _
        rw [if_pos (by rw [e])]
        rfl
      refine ⟨hΓ.symm ▸ h₀.1,?_,?_⟩
      · intro u v
        change (G'.γ i s y : V i→L[ℝ]V i→L[ℝ]ℝ) u v = (G'.γ i s y) v u
        rw [hg]
        exact h₀.2.1 u v
      · intro u hu
        change 0 < (G'.γ i s y : V i→L[ℝ]V i→L[ℝ]ℝ) u u
        rw [hg]
        exact h₀.2.2 u hu
  refine ⟨pos,?_⟩
  intro j U
  let snap:ℝ×Ω→ℝ×Ω:=fun z=>(1,z.2)
  have snaps:ContDiff ℝ ∞ snap:=contDiff_const.prodMk contDiff_snd
  have target(z:ℝ×Ω)(h:z∈U):snap z∈({(1:ℝ)}:Set ℝ)×ˢ(θ j.1 j.2).target :=
    ⟨mem_singleton 1,h.2⟩
  let Γ:ℝ×Ω→ℝ:=G.capGamma θ j∘snap
  let g:ℝ×Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ:=G.capScreen θ j∘snap
  let Y₀:ℝ×Ω→Ω:=G.capY θ j∘snap
  let W₀:ℝ×Ω→Ω:=G.capW θ j∘snap
  obtain ⟨ΓS,gS,YS,WS⟩:=old j
  have hΓ:ContDiffOn ℝ ∞ Γ U:=ΓS.comp snaps.contDiffOn target
  have hg:ContDiffOn ℝ ∞ g U:=gS.comp snaps.contDiffOn target
  have hY:ContDiffOn ℝ ∞ Y₀ U:=YS.comp snaps.contDiffOn target
  have hW:ContDiffOn ℝ ∞ W₀ U:=WS.comp snaps.contDiffOn target
  have bY:ContDiffOn ℝ ∞ (G'.capY θ j) U:=hY
  have bW:ContDiffOn ℝ ∞ (G'.capW θ j) U:=hW
  cases flag:inner j.1
  · refine ⟨hΓ.congr ?_,hg.congr ?_,bY,bW⟩ <;> intro z hz <;>
      simp [Γ,g,snap,G',c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,flag,
        C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels.capGamma,
        C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels.capScreen]
  · let tr:ℝ×Ω→ℝ×ℝ×ℝ:=fun z=>trace j.1 ((θ j.1 j.2).symm z.2)
    have trS:ContDiffOn ℝ ∞ tr U:=(htr j).comp contDiff_snd.contDiffOn (fun _ h=>h.2)
    have valid(z:ℝ×Ω)(Z:z∈U):0<Γ z ∧ (∀u v,g z u v=g z v u) ∧ ∀v,v≠0→0<g z v v:=by
      let e:=θ j.1 j.2
      let y:=e.symm z.2
      let A:Ω→L[ℝ]V j.1:=mfderiv PC (𝓘(ℝ,V j.1)) e.symm z.2
      let J:V j.1→L[ℝ]Ω:=mfderiv (𝓘(ℝ,V j.1)) PC e y
      have xT:z.2∈e.target:=Z.2
      have yS:y∈e.source:=e.map_target xT
      have xx:e y=z.2:=e.right_inv xT
      have dI:ContMDiffAt PC (𝓘(ℝ,V j.1)) ∞ e.symm z.2:=(θI j.1 j.2).contMDiffAt (e.open_target.mem_nhds xT)
      have dJ:ContMDiffAt (𝓘(ℝ,V j.1)) PC ∞ e y:=(θS j.1 j.2).contMDiffAt (e.open_source.mem_nhds yS)
      have near:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 z.2](id:Ω→Ω):=
        (e.open_target.eventually_mem xT).mono (fun _ ht=>e.right_inv ht)
      have Ja(v:Ω):J (A v)=v:=by
        have h:=near.mfderiv_eq (I:=PC) (I':=PC)
        rw [mfderiv_id] at h
        have d:=mfderiv_comp_apply z.2 (dJ.mdifferentiableAt (by simp)) (dI.mdifferentiableAt (by simp))
          (v:TangentSpace PC z.2)
        exact d.symm.trans (DFunLike.congr_fun h v)
      refine ⟨(p j.1 y).1,?_,?_⟩
      · intro u v
        exact (p j.1 y).2.1 (A u) (A v)
      · intro v hv
        have a:A v≠0:=by
          intro e
          have q:=Ja v
          rw [e,map_zero] at q
          exact hv q.symm
        exact (p j.1 y).2.2 (A v) a
    have deformed:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
      U Prod.fst Γ (fun z=>(tr z).1) (fun z=>(tr z).2.1) (fun z=>(tr z).2.2) g Y₀
      contDiff_fst.contDiffOn hΓ trS.fst trS.snd.fst trS.snd.snd hg hY (fun _ h=>h.1) valid
    let h(z:ℝ×Ω):=actualAngularCapCanonicalFactor z.1 (g z (Y₀ z) (Y₀ z)) (tr z).1 (tr z).2.1 (tr z).2.2
    have own(z:ℝ×Ω)(Z:z∈U):
        (G'.capGamma θ j z=h z*Γ z) ∧
        (G'.capScreen θ j z=h z • c30rTod5NativeSharpEndScreen (g z) (Y₀ z) (actualAngularCapJitter z.1)):=by
      let e:=θ j.1 j.2
      let y:=e.symm z.2
      let A:Ω→L[ℝ]V j.1:=mfderiv PC (𝓘(ℝ,V j.1)) e.symm z.2
      let J:V j.1→L[ℝ]Ω:=mfderiv (𝓘(ℝ,V j.1)) PC e y
      have xT:z.2∈e.target:=Z.2
      have yS:y∈e.source:=e.map_target xT
      have xx:e y=z.2:=e.right_inv xT
      have dI:ContMDiffAt PC (𝓘(ℝ,V j.1)) ∞ e.symm z.2:=(θI j.1 j.2).contMDiffAt (e.open_target.mem_nhds xT)
      have dJ:ContMDiffAt (𝓘(ℝ,V j.1)) PC ∞ e y:=(θS j.1 j.2).contMDiffAt (e.open_source.mem_nhds yS)
      have near:(e.symm∘e : Y j.1→Y j.1)=ᶠ[𝓝 y](id:Y j.1→Y j.1):=
        (e.open_source.eventually_mem yS).mono (fun _ ht=>e.left_inv ht)
      let v:V j.1:=G.Yfield j.1 1 y
      have iv:A (J v)=v:=by
        have hp:=near.mfderiv_eq (I:=𝓘(ℝ,V j.1)) (I':=𝓘(ℝ,V j.1))
        rw [mfderiv_id] at hp
        have dIe:ContMDiffAt PC (𝓘(ℝ,V j.1)) ∞ e.symm (e y):=xx.symm ▸ dI
        have d:=mfderiv_comp_apply y (dIe.mdifferentiableAt (by simp)) (dJ.mdifferentiableAt (by simp))
          (v:TangentSpace (𝓘(ℝ,V j.1)) y)
        have h:=d.symm.trans (DFunLike.congr_fun hp v)
        have hx : (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) = A := by
          change (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) = mfderiv PC (𝓘(ℝ,V j.1)) e.symm z.2
          rw [xx]
        have h' : (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) (J v) = v := by
          change (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) (J v) = v at h
          exact h
        rw [←hx]
        exact h'
      have rate:g z (Y₀ z) (Y₀ z)=G.γ j.1 1 y v v:=by
        change G.γ j.1 1 y (A (J v)) (A (J v))=_
        rw [iv]
      have hz:h z=actualAngularCapCanonicalFactor z.1 (G.γ j.1 1 y v v) (tr z).1 (tr z).2.1 (tr z).2.2:=by
        dsimp only [h];rw [rate]
      refine ⟨?_,?_⟩
      · rw [hz]
        simp [G',Γ,snap,y,e,v,tr,c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,flag,
          C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels.capGamma]
      · rw [hz]
        let q₀ : V j.1→L[ℝ]V j.1→L[ℝ]ℝ := G.γ j.1 1 y
        let f₀ := actualAngularCapCanonicalFactor z.1 (q₀ v v) (tr z).1 (tr z).2.1 (tr z).2.2
        let qNew : V j.1→L[ℝ]V j.1→L[ℝ]ℝ := G'.γ j.1 z.1 y
        have h₀ : qNew =
            f₀ • c30rTod5NativeSharpEndScreen (E:=V j.1) q₀ v (actualAngularCapJitter z.1) := by
          change (if inner j.1 then _ else _) = _
          rw [if_pos (by rw [flag])]
          rfl
        change qNew.bilinearComp A A =
          f₀ • c30rTod5NativeSharpEndScreen (E:=Ω) (q₀.bilinearComp A A) (J v) (actualAngularCapJitter z.1)
        rw [h₀]
        exact tod5_same_actual_cap_rank_and_scale_rechart (E:=V j.1) (F:=Ω) q₀ A J v iv (actualAngularCapJitter z.1) f₀
    exact ⟨deformed.1.congr (fun z hz=>(own z hz).1),
      deformed.2.1.congr (fun z hz=>(own z hz).2),bY,bW⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_heterogeneous_angles_and_their_native_ernst_potential_traces_pay_the_actual_closed_parameter_cap_fields
